# =======================================
# Leitura da matriz 
# =======================================

import re

def ler_entrada(caminho_arquivo):
    with open(caminho_arquivo, 'r') as arquivo:
        linhas = [linha.strip() for linha in arquivo if linha.strip()]

    objetivo = linhas[0].lower()
    correspondencia_obj = re.match(r'(max|min)\s+z\s*=\s*(.*)', objetivo) #separa a string da função objetiva

    maximizacao = correspondencia_obj.group(1) == 'max'
    expressao_objetivo = correspondencia_obj.group(2)

    padrao_variavel = re.compile(r'([+-]?\s*\d*\.?\d*)x(\d+)') #identifica os termos (-3x)
    indices_variaveis = set()                                  #separa eles (-3)

    def processar_expressao(expr):
        termos = {}
        for coef, var in padrao_variavel.findall(expr.replace('-', '+-')):
            coef = coef.replace(' ', '')
            if coef in ('', '+', '-'): # (-) -> (-1)
                coef += '1'
            termos[int(var)] = float(coef)
            indices_variaveis.add(int(var))
        return termos      #{1: 6.0, 2: 2.0, 3: -1.0}

    objeto_processado = processar_expressao(expressao_objetivo)
    num_variaveis = max(indices_variaveis)

    coeficientes = [objeto_processado.get(i + 1, 0.0) for i in range(num_variaveis)] 

    restricoes = []
    for linha in linhas[1:]:
        if '<=' in linha:
            lado_esquerdo, lado_direito = linha.split('<=')
            operador = '<='
        elif '>=' in linha or '=>' in linha:
            lado_esquerdo, lado_direito = re.split(r'>=|=>', linha)
            operador = '>='
        else:
            lado_esquerdo, lado_direito = linha.split('=')
            operador = '='

        lhs_processado = processar_expressao(lado_esquerdo)
        linha_A = [lhs_processado.get(i + 1, 0.0) for i in range(num_variaveis)]
        valor_b = float(lado_direito.strip())

        restricoes.append((linha_A, operador, valor_b)) #junta A e B

    return maximizacao, coeficientes, restricoes


def transformar_para_forma_padrao(coeficientes, restricoes):
    matriz_A = []
    vetor_b = []

    novos_coeficientes = coeficientes[:]
    contador_slack = 0
    total_restricoes = len(restricoes)

    for linha_A, operador, valor_b in restricoes:
        linha = linha_A[:]
        slack = [0] * total_restricoes

        if operador == '<=':
            slack[contador_slack] = 1
            novos_coeficientes.append(0)
        elif operador == '>=':
            slack[contador_slack] = -1
            novos_coeficientes.append(0)
        else:  # igualdade
            novos_coeficientes.append(0)

        linha.extend(slack)
        matriz_A.append(linha)
        vetor_b.append(valor_b)

        contador_slack += 1

    return novos_coeficientes, matriz_A, vetor_b

# =======================================
# Funções de Álgebra
# =======================================

def calcular_determinante(matriz):
    if len(matriz) == 1:
        return matriz[0][0]
    if len(matriz) == 2:
        return matriz[0][0] * matriz[1][1] - matriz[0][1] * matriz[1][0]

    resultado_determinante = 0
    for coluna in range(len(matriz)):
        submatriz = [linha[:coluna] + linha[coluna + 1:] for linha in (matriz[1:])]
        sinal = (-1) ** coluna
        resultado_determinante += sinal * matriz[0][coluna] * calcular_determinante(submatriz)
    return resultado_determinante

def multiplicar_matrizes(matriz_a, matriz_b):
    num_linhas_a = len(matriz_a)
    num_colunas_b = len(matriz_b[0])
    num_colunas_a = len(matriz_a[0])

    resultado = [[0 for _ in range(num_colunas_b)] for _ in range(num_linhas_a)]
    for linha in range(num_linhas_a):
        for coluna in range(num_colunas_b):
            for k in range(num_colunas_a):
                resultado[linha][coluna] += matriz_a[linha][k] * matriz_b[k][coluna]
    return resultado

def calcular_inversa(matriz):
    tamanho = len(matriz)
    identidade = [[float(i == j) for i in range(tamanho)] for j in range(tamanho)]
    matriz_ampliada = [linha[:] + identidade[i] for i, linha in enumerate(matriz)]

    for i in range(tamanho):
        if matriz_ampliada[i][i] == 0:
            for j in range(i + 1, tamanho):
                if matriz_ampliada[j][i] != 0:
                    matriz_ampliada[i], matriz_ampliada[j] = matriz_ampliada[j], matriz_ampliada[i]
                    break
        divisor = matriz_ampliada[i][i]
        matriz_ampliada[i] = [m / divisor for m in matriz_ampliada[i]]
        for j in range(tamanho):
            if j != i:
                fator = matriz_ampliada[j][i]
                matriz_ampliada[j] = [matriz_ampliada[j][k] - fator * matriz_ampliada[i][k] for k in range(2 * tamanho)]

    return [linha[tamanho:] for linha in matriz_ampliada]


# =======================================
# Funções Auxiliares do Simplex
# =======================================

def adicionar_variaveis_artificiais(matriz_A, vetor_b, coeficientes):
    import copy

    m = len(matriz_A) # n. de restrições
    n = len(matriz_A[0]) # n. de colunas

    matriz_artificial = copy.deepcopy(matriz_A)
    coeficientes_artificiais = [0 for _ in range(n)]

    for i in range(m):                                  #identidade
        coluna = [1 if j == i else 0 for j in range(m)]
        for j in range(m):
            matriz_artificial[j].append(coluna[j])
        coeficientes_artificiais.append(1)

    base_inicial = [n + i for i in range(m)]

    return matriz_artificial, vetor_b[:], coeficientes_artificiais, base_inicial


def verificar_variaveis_artificiais_na_base(base, n_original, n_artificiais): #fim fase 1
    return any(x >= n_original for x in base)

# =======================
# Algoritmo Simplex de Duas Fases
# =======================

def simplex_fase1(coeficientes, matriz_A, vetor_b, base_inicial):
    
    m = len(matriz_A) # restrições / var.
    n = len(matriz_A[0])
    n_artificiais = n - len(coeficientes) + len(base_inicial)
    iteracao = 1
    
    base = base_inicial.copy()
    nao_base = [j for j in range(n) if j not in base]
    
    print("\n Início da Fase I ")
    
    while True:
        print(f"\n== Iteração {iteracao} - Fase I ==")
        print(f"Base Atual: {base}")
        
        B = [[matriz_A[i][j] for j in base] for i in range(m)]
        B_inv = calcular_inversa(B)
        
        x_B = multiplicar_matrizes(B_inv, [[vetor_b[i]] for i in range(m)]) 
        x = [0] * n
        for i, j in enumerate(base):
            x[j] = x_B[i][0]
        
        print("Fim Solução Basica")
        print("Variáveis na base:", [x[j] for j in base])
        
        c_B = [coeficientes[j] for j in base] # coeficientes p/ *λ
        lambda_ = multiplicar_matrizes([c_B], B_inv)[0]
        
        print("Vetor Multiplicador (λ):", lambda_)
        
        custos_relativos = {}
        for j in nao_base: #verificar solução otima >= 0
            a_j = [matriz_A[i][j] for i in range(m)]
            c_j = coeficientes[j]
            custos_relativos[j] = c_j - sum(lambda_[i] * a_j[i] for i in range(m))
        
        print("Custos Relativos (c̄):", custos_relativos)
        
        if all(cr >= -1e-10 for cr in custos_relativos.values()):
            print("Todos custos relativos são não-negativos.")
            print("Verificando variáveis artificiais na base...")
            
            variaveis_art_na_base = [j for j in base if j >= len(coeficientes) - n_artificiais]
            
            ja_tem_artificial_positiva = any(x[j] > 1e-6 for j in variaveis_art_na_base)
            
            if ja_tem_artificial_positiva:
                print("Existem variáveis artificiais com valor maior que zero.")
                print("Problema considerado infactível.")
                return x, base, "infactivel"
            
            print("Fase I concluída com sucesso.")
            return x, base, "factivel"
        
        j_entra = min(custos_relativos.items(), key=lambda item: item[1])[0]
        
        print(f"Variável x{j_entra} entra na base.")
        
        a_j = [[matriz_A[i][j_entra]] for i in range(m)]
        y = multiplicar_matrizes(B_inv, a_j)
        
        print("Direção simplex (y):", [y[i][0] for i in range(m)])
        
        if all(y_i[0] <= 0 for y_i in y):
            print("Todas as direções são não-positivas.")
            print("Problema original é ilimitado.")
            return x, base, "ilimitado"
        
        razoes = {}
        for i in range(m):
            razoes[i] = x_B[i][0] / y[i][0] if y[i][0] > 0 else float('inf')
        
        i_sai = min(razoes.items(), key=lambda item: item[1])[0]
        j_sai = base[i_sai]
        
        print(f"Variável x{j_sai} sai da base (razão mínima = {razoes[i_sai]:.6f}).")
        
        base[i_sai] = j_entra
        nao_base = [j for j in range(n) if j not in base]
        
        print("Base atualizada:", base)
        
        iteracao += 1


def simplex_fase2(coeficientes, matriz_A, vetor_b, base_inicial):
   
    m = len(matriz_A)
    n = len(matriz_A[0])
    iteracao = 1
    
    base = base_inicial.copy()
    nao_base = [j for j in range(n) if j not in base]
    
    print("\n>>> Início da Fase II <<<")
    
    while True:
        print(f"\n== Iteração {iteracao} - Fase II ==")
        print(f"Base Atual: {base}")
        
        B = [[matriz_A[i][j] for j in base] for i in range(m)]
        B_inv = calcular_inversa(B)
        
        x_B = multiplicar_matrizes(B_inv, [[vetor_b[i]] for i in range(m)])
        x = [0] * n
        for i, j in enumerate(base):
            x[j] = x_B[i][0]
        
        print("-> Solução Básica Computada")
        print("Variáveis na base:", [x[j] for j in base])
        
        c_B = [coeficientes[j] for j in base]
        lambda_ = multiplicar_matrizes([c_B], B_inv)[0]
        
        print("-> Vetor Multiplicador (λ):", lambda_)
        
        custos_relativos = {}
        for j in nao_base:
            a_j = [matriz_A[i][j] for i in range(m)]
            c_j = coeficientes[j]
            custos_relativos[j] = c_j - sum(lambda_[i] * a_j[i] for i in range(m))
        
        print("-> Custos Relativos (c̄):", custos_relativos)
        
        if all(cr >= -1e-10 for cr in custos_relativos.values()):
            print("Todos custos relativos são não-negativos.")
            print("Solução ótima alcançada!")
            z = sum(coeficientes[j] * x[j] for j in range(n))
            return x, z, "otimo"
        
        j_entra = min(custos_relativos.items(), key=lambda item: item[1])[0]
        print(f"Variável x{j_entra} entra na base.")
        
        a_j = [[matriz_A[i][j_entra]] for i in range(m)]
        y = multiplicar_matrizes(B_inv, a_j)
        
        print("Direção simplex (y):", [y[i][0] for i in range(m)])
        
        if all(y_i[0] <= 0 for y_i in y):
            print("Todas as direções são não-positivas.")
            print("Problema é ilimitado.")
            return x, 0, "ilimitado"
        
        razoes = {}
        for i in range(m):
            razoes[i] = x_B[i][0] / y[i][0] if y[i][0] > 0 else float('inf')
        
        i_sai = min(razoes.items(), key=lambda item: item[1])[0]
        j_sai = base[i_sai]
        
        print(f"Variável x{j_sai} sai da base (razão mínima = {razoes[i_sai]:.6f}).")
        
        base[i_sai] = j_entra
        nao_base = [j for j in range(n) if j not in base]
        
        print("Base atualizada:", base)
        
        iteracao += 1

# =======================
# Execução Principal
# =======================


def executar():
    maximizacao, coeficientes, restricoes = ler_entrada('input.txt')
    print("Tipo de problema definido:", "Maximização" if maximizacao else "Minimização")

    coeficientes_padrao, matriz_A, vetor_b = transformar_para_forma_padrao(coeficientes, restricoes)

    if maximizacao:
        coeficientes_padrao = [-ci for ci in coeficientes_padrao]

    m = len(matriz_A)
    n = len(matriz_A[0])
    matriz_artificial, vetor_b_art, coeficientes_artificiais, base_inicial = adicionar_variaveis_artificiais(matriz_A, vetor_b, coeficientes_padrao)
    n_art = len(matriz_artificial[0])

    print("\n[Fase 1] Buscando base viável...")
    solucao_fase1, base_fase1, status_f1 = simplex_fase1(coeficientes_artificiais, matriz_artificial, vetor_b_art, base_inicial)

    if status_f1 == "infactivel":
        print("\n*** O problema não possui solução viável (infactível) ***")
        return

    print("\n[Fase 2] Resolvendo problema original...")
    base_fase2 = [j for j in base_fase1 if j < n]
    folgas_disponiveis = [j for j in range(n) if j not in base_fase2]
    while len(base_fase2) < m:
        base_fase2.append(folgas_disponiveis.pop(0))

    x_final, z_final, status_f2 = simplex_fase2(coeficientes_padrao, matriz_A, vetor_b, base_fase2)

    if status_f2 == "ilimitado":
        print("\n*** O problema é ilimitado (não possui solução ótima finita) ***")
        return

    if maximizacao:
        z_final = -z_final

    print("\n----- Resultado Final -----")
    print("Valores das variáveis (x):")
    for idx, val in enumerate(x_final[:len(coeficientes)]):
        print(f" x{idx + 1} = {val:.6f}")
    print(f"Valor ótimo da função objetivo (Z): {z_final:.6f}")
    print("---------------------------")

if __name__ == '__main__':
    executar()