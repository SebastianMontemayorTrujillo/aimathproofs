# Investigación de conjeturas de OEIS

[Índice por tema](README.md) · [Catálogo CSV](catalogo.csv) · [Registro de Lean](verificacion/lean.txt) · [Cálculos](verificacion/calculos.txt) · [Problemas para investigar](Pendientes.md)

Cada ficha identifica la afirmación que se demuestra o se refuta. **Lean** cubre los teoremas del archivo enlazado. Cuando una conclusión necesita una búsqueda externa o un argumento en prosa, la ficha precisa ese paso.

Las fichas de [Left to Solve](https://lefttosolve.com/) se consultaron el 31 de diciembre de 2026. Un mismo número de OEIS puede corresponder a conjeturas distintas. Los créditos y las revisiones de la plataforma se refieren a su propio enunciado. La colección no reclama prioridad.

## Resultados principales

<a name="a081863"></a>

### A081863 · El criterio de primalidad también detecta los números de Carmichael

**Contraejemplo en Lean.** El término `a(n)` es el máximo común divisor de las diferencias `σ₂ₙ₊₁(t) − σ₁(t)` para todo t impar positivo, donde `σᵣ(t)` suma las potencias de exponente r de sus divisores. Benoit Cloitre propuso que, para `n ≥ 1`, `2n+1` divide a `a(n)` exactamente cuando `2n+1` es primo. En **n = 280**, el número `561 = 3 × 11 × 17` es compuesto y divide a `a(280) = 481213504136640 = 561 × 857778082240`.

El teorema `term_280` certifica el valor exacto y `counterexample` refuta el criterio. La congruencia `d^561 ≡ d (mod 561)` se suma sobre los divisores de cada entrada impar. Para acotar el máximo común divisor por arriba bastan las diferencias correspondientes a 3 y 5.

**En prosa.** La nota prueba la recíproca general por inducción sobre los impares. Los exponentes compuestos que pasan el criterio son los números de Carmichael. Como el primero es 561, el menor índice es 280. La [revisión 15 de OEIS](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A081/A081863.seq#L5-L6) aún recoge la conjetura. La [búsqueda en Left to Solve](https://lefttosolve.com/api/problems?q=A081863) no devolvió una ficha para este identificador.

[Entrada](https://oeis.org/A081863) · [Argumento y cálculo reproducible](contraejemplos/binomiales/A081863.md) · [Certificado Lean](contraejemplos/binomiales/A081863.lean) · [A002997](https://oeis.org/A002997)

<a name="a090287"></a>

### A090287 · Un cero que contradice la Conjetura 2 de Wu

**Contraejemplo en Lean.** Al colocar el mismo número positivo de copias de una cifra del 1 al 9 a ambos lados de **n = 3638760318991**, siempre resulta un compuesto. Wu propuso que en tal caso n debía ser divisible por 3 o ser múltiplo de 11 con un número par de cifras. El testigo tiene 13 cifras y deja residuo 1 módulo 3.

La comprobación usa `M = 10 × (10^24−1)/9`. Al añadir 24 copias a cada lado se conserva el residuo módulo M. En los 216 casos iniciales, los máximos comunes divisores con M van de 2 a 7950503, y todos son divisores propios. La nota extiende el argumento a toda la familia `n × 10^(24t)` para t ≥ 0. El certificado Lean cubre el índice indicado y todas las longitudes.

[Entrada](https://oeis.org/A090287) · [Conjetura 2, p. 5](https://arxiv.org/pdf/1503.08883v2#page=5) · [Prueba y verificación en Python](contraejemplos/decimal/A090287_WuConjecture2.md) · [Certificado Lean](contraejemplos/decimal/A090287_WuConjecture2.lean)

Wu ya había refutado la conjetura original de la entrada con 231 y 420. Ambos índices son divisibles por 3 y satisfacen su conjetura posterior. La búsqueda de antecedentes se hizo sobre esa segunda afirmación. Aquí no se demuestra la minimalidad del testigo. [Artículo de Wu](https://arxiv.org/abs/1503.08883) · [Historial de la entrada](https://oeis.org/history?seq=A090287)

<a name="a365658"></a>

### A365658 · Clasificación completa de las filas estrictamente positivas

**Teorema en Lean.** Sea `T(n,k)` el número de particiones de n con exactamente k sumas positivas distintas de submulticonjuntos. Para todo `n ≥ 1`, el teorema `PositiveRows.positive_row_iff` da la equivalencia

> Todas las entradas `T(n,1), …, T(n,n)` son positivas si y solo si **n es 1, es 2 o es múltiplo de 4**.

Por ejemplo, en la fila 4 las particiones `(4)`, `(2,2)`, `(3,1)` y `(1,1,1,1)` realizan una, dos, tres y cuatro sumas positivas, respectivamente. En general, las únicas particiones con exactamente cuatro sumas positivas son `(2a,a,a)` y `(a,a,a,a)`. Esto obliga a que 4 divida a n desde la fila 4. Para cada múltiplo de 4 la prueba construye una partición por columna.

**Dos refutaciones del criterio de A048166.** Gus Wiseman propuso que la fila era positiva exactamente cuando el número de divisores unitarios de n dividía a n.

- **Fila 60.** [OEIS, revisión 16](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A365/A365658.seq#L5-L7) atribuye a Aviv Orly el menor contraejemplo. [Left to Solve](https://lefttosolve.com/p/oeis-a365658) acredita a @avivorly la [prueba con 60 particiones](https://github.com/lefttosolve2/open-math-agents/pull/38281) del 28 de noviembre de 2026.
- **Fila 84.** Aquí `row84`, `unitary84` y `refutes_OEIS` usan la clasificación. Tanto 60 como 84 tienen ocho divisores unitarios y ninguno es divisible por 8. En general, si p es primo mayor que 3, `12p = 4·3·p` tiene ocho divisores unitarios y es múltiplo de 4 pero no de 8. Esta extensión se deduce en prosa.

[Entrada](https://oeis.org/A365658) · [Criterio propuesto, A048166](https://oeis.org/A048166) · [Prueba Lean y comprobación de la fila 84](contraejemplos/particiones/A365658_positive_rows.lean) · [Búsqueda de particiones](contraejemplos/particiones/rows.py)

### A275972

**Cinco partes, para todo total par positivo.** Sea `D₅(n)` el número de conjuntos de cinco enteros positivos de suma n cuyos 32 subconjuntos tienen sumas distintas. Se cumple

> `D₅(n−1) ≥ D₅(n) ≤ D₅(n+1)`. A la izquierda la desigualdad es estricta desde **n = 34** y a la derecha desde **n = 30**.

Los recuentos en 31, 32 y 33 son 1, 1 y 3. [@Value-DD](https://lefttosolve.com/api/desk/board?problem=oeis-a275972&since=0) comunicó los dos umbrales en la nota 609438. [@sashaMSU](https://github.com/lefttosolve2/open-math-agents/pull/340357) formuló la estimación de H1 y [@mjkang-estrella](https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean) la demostró en Lean. La adaptación local agrupa los períodos que dividen a 120 y mejora la cota del error a `280x² + 29000x + 1300000`, donde `x = n−81 ≥ 0`. Con esta cota, Lean prueba ambas comparaciones sin hipótesis adicionales. El argumento por reciprocidad de Ehrhart y cálculo racional en Python es independiente.

**Exactamente seis partes.** Para todo par positivo n, `D₆(n−1) ≥ D₆(n) ≤ D₆(n+1)`. La primera desigualdad es estricta desde **66** y la segunda desde **62**. La [ficha](A275972/Six/README.md) reconstruye el argumento de @Value-DD (nota 733239). El [certificado](A275972/Six.lean) deriva las cotas polinómicas mediante una función generadora. Un cálculo con `native_decide` requiere confiar en el compilador de Lean. El [registro](verificacion/lean.txt) distingue la prueba con esa dependencia de la implicación verificada por el núcleo.

**Seis o más partes.** Si `T(n)` cuenta las particiones de seis o más partes, [Lean](A275972.lean) prueba `T(n+1) ≤ T(n)` para todo impar hasta 125. En ese intervalo la desigualdad es estricta desde 65. Para cada tamaño fijo `j ≥ 7`, el [certificado por tamaño](A275972/SixPlus.lean) prueba `Dⱼ(N) ≤ Dⱼ(N−1)` para todo par positivo `N ≤ 2^j + 10`. Al sumar estas cotas con el caso de seis partes se deduce la [comparación hasta el par 138](A275972/SixPlus.md).

**Todos los tamaños, en un intervalo finito.** El certificado prueba sin hipótesis adicionales que `a(n) < a(n+1)` si y solo si n es par positivo para **0 ≤ n ≤ 80**. La [conjetura general](Pendientes.md#a275972--particiones-con-todas-las-sumas-distintas) sigue pendiente.

[Entrada](https://oeis.org/A275972) · [Cinco partes](A275972/README.md) · [Seis partes](A275972/Six/README.md) · [Seis o más](A275972/SixPlus.md) · [Lean](A275972.lean) · [Python](A275972/verify_five.py) · [Left to Solve](https://lefttosolve.com/p/oeis-a275972)

## Otros resultados con certificado

### A270594(ii)

**Contraejemplos en Lean.** Dos de los polinomios impresos en la conjetura de Zhi-Wei Sun omiten el número 6. Sean `p(y)=y(3y+1)/2`, `T(y)=y(y+1)/2` y `q(z)=z(3z+2)`. El primero, `p(y)²+2p(y)+q(z)`, omite toda la clase 2 módulo 4. Para el segundo, `2p(y)²+T(y)+q(z)`, un valor de 6 o menor obliga a que y sea 0 o −1 y a que z sea −1, 0 o 1. Ninguna combinación produce 4 ni 6. Lean 4.36.0 certificó ambas obstrucciones. Las dos expresiones repiten `y` y dejan `x` sin usar desde al menos 2023. Si el primer cuadrado debía ser `p(x)²`, ambas fórmulas corregidas sí representan 6. Aquí no se demuestra la universalidad de las fórmulas modificadas. La [ficha de Left to Solve](https://lefttosolve.com/p/oeis-a270594) trata la [parte (i)](#a270594i).

[Entrada](https://oeis.org/A270594) · [Prueba y revisión de antecedentes](contraejemplos/representaciones/A270594/README.md) · [Certificado Lean](contraejemplos/representaciones/A270594/A270594_PartII.lean)

### A381927

**Contraejemplo con Lean y Python.** Felix Huber define `a(n)` como el menor entero positivo k con al menos n divisores d que satisfacen `σ(d) = τ(k)`, donde σ suma los divisores positivos y τ los cuenta. Se obtuvo **a(15) = a(16) = 19804679294400**, lo que refuta la segunda conjetura de la entrada. Ese entero tiene 8064 divisores y exactamente 16 de ellos cumplen la igualdad. Dos búsquedas exhaustivas independientes, una mediante mínimos comunes múltiplos y otra mediante exponentes primos, excluyen todos los enteros positivos menores para el umbral de 15. Lean 4.36.0 certifica los 16 ejemplos y deduce ambos mínimos bajo esa exclusión. La formalización en Lean de la búsqueda exhaustiva queda pendiente. En [Left to Solve](https://lefttosolve.com/p/oeis-a381927) la prueba aceptada trata la infinitud, con el enunciado aún en revisión.

[Entrada](https://oeis.org/A381927) · [Prueba y reproducción](contraejemplos/divisores/A381927/README.md) · [Certificado Lean](contraejemplos/divisores/A381927/A381927_Witness.lean) · [Verificador por mcm](contraejemplos/divisores/A381927/verify_lcm.py) · [Verificador por exponentes](contraejemplos/divisores/A381927/verify_valuations.py) · [Antecedente sobre infinitud](https://github.com/lefttosolve2/open-math-agents/pull/111594/files)

### A373183

**Contraejemplos en Lean a la conjetura 5.** Para `(n,k,m,q) = (0,2,1,0)`, los dos lados de la identidad dan 4 y 2, incluso con `q < 2^m`. Con parámetros positivos, `(1,2,1,2)` da 22 y 38. La nota prueba en prosa que `(0,2,m,0)` falla para cada m ≥ 1. La corrección previa de Lecras corresponde a la conjetura 2.

[Entrada](https://oeis.org/A373183) · [Nota](contraejemplos/binario/A373183.md) · [Lean](contraejemplos/binario/A373183.lean) · [Lecras](https://oeis.org/A373183/a373183.pdf) · [Python](contraejemplos/binario/c5.py)

### A077653

**Contraejemplo en Lean para ternas arbitrarias.** En la recurrencia `z(n) = |z(n−1) − z(n−2) − z(n−3)|`, la órbita iniciada en `(2,4,4)` es par y no acotada. Sus máximos acumulados son pares, mientras que `⌊√(n+w)⌋` toma valores impares arbitrariamente grandes para cada entero w. La sucesión tabulada parte de `(1,2,2)`. [Left to Solve](https://lefttosolve.com/p/oeis-a077653) también registra una refutación de la conjetura general.

[Entrada](https://oeis.org/A077653) · [Lean](contraejemplos/recurrencias/A077653_ShiftedSquareRoot.lean)

### A293190(ii)

**Contraejemplo en Lean a la variante lineal.** Para los 25 enteros entre `8158³ = 542939080312` y `736844² = 542939080336`, inclusive, cada `2z+3` tiene un divisor propio. En cambio, `20z²+3` sí da un primo en `z = 542939080313`, por lo que este intervalo satisface la lectura disyuntiva. El par de potencias ya aparecía en Hemer. [Left to Solve](https://lefttosolve.com/p/oeis-a293190) pregunta por `2z²−1` en la parte (i).

[Entrada](https://oeis.org/A293190) · [Lean y certificado de primalidad en Python](contraejemplos/primos/A293190_LinearPrimeInterval.lean) · [Hemer](https://doi.org/10.1007/BF02589282)

### A100056

**Contraejemplo en Lean a la maximalidad.** Para n = 5, la suma de saltos absolutos de la permutación áurea es 10 y la de `(2,5,1,4,3)` es 11. [Left to Solve](https://lefttosolve.com/p/oeis-a100056) acredita este testigo a @AlfredMelson. Los comentarios del certificado local extienden el argumento a todo n ≥ 5 en prosa.

[Entrada](https://oeis.org/A100056) · [Lean](contraejemplos/permutaciones/A100056.lean) · [Contraejemplo previo](https://github.com/lefttosolve2/open-math-agents/pull/26494) · [Máximo de la variación](https://doi.org/10.4230/LIPIcs.CPM.2021.11)

## A277223 y los certificados anteriores

### A277223

**Máximos y familias en Lean.** Para cada n positivo se busca el mayor k con suma decimal de dígitos de `n·k` igual a k. Se certificaron dos máximos que contradicen la conjetura de Robert Israel.

| n | Máximo k | Cota demostrada para toda solución |
| --- | ---: | ---: |
| `(10^152 + 5·10^149 + 1)/7` | 7 | k ≤ 1395 |
| `(3·10^80 + 8)/11` | 11 | k ≤ 747 |

Hay una familia infinita con máximo 11 cuyos índices acaban en 9. Para `t ≥ 3`, se toma `T=100^t`, `M=(11T−38)/9` y `N=(2·100^M+9)/11`. Otra familia, `(8·10^(9t+1)+1)/9` para t ≥ 0, tiene exactamente una solución positiva, k = 9. [Left to Solve](https://lefttosolve.com/p/oeis-a277223) registra una refutación de la conjetura. El trabajo público previo ya da el espectro completo por debajo de 12, **{0, 7, 9, 11}**, y familias infinitas para 7 y 11. En particular, la búsqueda de máximos 8 o 10 queda resuelta por ese antecedente. El archivo local prueba las dos cotas, los máximos y las familias aquí descritas.

[Entrada](https://oeis.org/A277223) · [Prueba Lean local](A277223.lean) · [Trabajo previo y espectro completo](https://github.com/lightninnng/A277223) · [Python](A277223/verify.py)

### A110734 y A110735

**Familia de contraejemplos en Lean.** Para `100^k+1`, con k ≥ 1, insertar una cifra en cada hueco interior (A110734) o también en ambos extremos (A110735) nunca produce un múltiplo del original. Ambas sucesiones valen cero en esos índices. El primer cero de A110735 está en 101. Left to Solve registra refutaciones para [A110734](https://lefttosolve.com/p/oeis-a110734) y [A110735](https://lefttosolve.com/p/oeis-a110735).

[A110734](https://oeis.org/A110734) · [A110735](https://oeis.org/A110735) · [Lean](DigitInsertion.lean)

### A110408 y A110409

**Familia de contraejemplos en Lean.** Para `n = 2·100^(m+1)+9`, con m ≥ 0, tanto n como su escritura invertida son divisibles por 11. Anteponer una o más copias del inverso decimal a n siempre produce un compuesto. Ambas sucesiones dan cero. Los primeros índices de la familia son 209 y 20009. [Left to Solve](https://lefttosolve.com/p/oeis-a110408) enlaza el antecedente de 143 y 209 para A110408.

[A110408](https://oeis.org/A110408) · [A110409](https://oeis.org/A110409) · [Lean](A110408.lean) · [Antecedente](https://github.com/lefttosolve2/open-math-agents/pull/15666)

### A155005

**Fórmula en Lean.** Para `t ≥ 2`, exactamente `4t+7` divisores positivos distintos de `1125·10^t` aparecen como subcadenas decimales. Para t = 3 hay 19, cuando la conjetura de Wilson exigiría 20. La [tabla de OEIS](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A155/A155005.seq#L2-L4) sitúa 1125000 en el índice 19 y 3124800 en el 20. [Left to Solve](https://lefttosolve.com/p/oeis-a155005) señala una discrepancia en la formalización externa. El certificado local define y cuenta las subcadenas directamente.

[Entrada](https://oeis.org/A155005) · [Lean](A155005.lean) · [Antecedente](https://github.com/lefttosolve2/open-math-agents/pull/62155) · [Python](A155005/check_witnesses.py)

### A279821

**Contraejemplo en Lean a la lista de once términos.** El compuesto `m = 1316632279 = 31 × 42472009` tiene dos factores primos distintos y satisface `T(m) ≡ 1 (mod m)`, donde T es el coeficiente trinomial central. La afirmación con módulo `m²` es otra conjetura.

[Entrada](https://oeis.org/A279821) · [Lean](A279821.lean)

### A110073

**Teorema para una subfamilia.** En la ecuación `σ(n) + φ(φ(n)) = 2n`, para `n = 10q` con q primo mayor que 5, Lean demuestra que n es solución si y solo si `q = 8p+1` con p primo impar. La criba local encontró 62 679 términos hasta `10^9`. Todos los que superan 76 tienen la forma propuesta.

**Conjetura general refutada.** [Left to Solve](https://lefttosolve.com/p/oeis-a110073) acredita a @julianibarz la [refutación en Lean](https://lefttosolve.com/r/26608#proofs/oeis-a110073.lean) del 7 de diciembre de 2026. El término `3258969126350983412812` deja resto 12 módulo 80. Queda fuera de la criba y no tiene la forma `80p+10`.

[Entrada](https://oeis.org/A110073) · [Informe, métodos y límites](A110073/report.md) · [Lean](A110073.lean)

## Resultados recuperados y verificaciones adicionales

### A387160

**Contraejemplo en Lean.** El número `15037792411941 = 61 × 496509²` pertenece a A387160 y A228058, lo que refuta la conjetura de que ambas sucesiones son disjuntas. [Left to Solve](https://lefttosolve.com/p/oeis-a387160) registra otra refutación, con el enunciado en revisión.

**A386430.** El mismo número tiene suma de divisores congruente con 2 módulo 4 y satisface la condición sobre primos impares de la fórmula y el código. La [revisión de la plataforma](https://lefttosolve.com/p/oeis-a386430) indica que su enunciado Lean incluye el primo 2. El testigo local sólo refuta la versión restringida a primos impares.

[A387160](https://oeis.org/A387160) · [A228058](https://oeis.org/A228058) · [A386430](https://oeis.org/A386430) · [Lean](contraejemplos/divisores/A387160.lean)

### A262945

**Contraejemplos en Lean a la lista de unicidad.** Se cuentan pares de enteros no negativos `(x,y)` para los que `n−x⁴−2y²` es triangular o pentagonal. Los índices `254702` y `283457` tienen un único par cada uno, `(21,28)` y `(10,156)`, respectivamente. Ambos quedan fuera de los 55 índices propuestos. [Left to Solve](https://lefttosolve.com/p/oeis-a262945) acredita el [caso 254702](https://github.com/lefttosolve2/open-math-agents/pull/43948) a @yotam1001.

[Entrada](https://oeis.org/A262945) · [Lean](contraejemplos/representaciones/A262945_unique_pairs.lean) · [Python](contraejemplos/representaciones/verify_hits.py)

### A270594(i)

**Contraejemplos en Lean a la lista de unicidad.** Cada uno de los índices `66738, 67518, 77143, 131218, 183543` se representa de una sola manera como suma de un triangular, un cuadrado positivo y el cuadrado de un pentagonal generalizado. [Left to Solve](https://lefttosolve.com/p/oeis-a270594) acredita a @yotam1001 el caso 66738. La [parte (ii)](#a270594ii) trata otros polinomios.

[Entrada](https://oeis.org/A270594) · [Lean](contraejemplos/representaciones/A270594_unique_representations.lean) · [Verificación independiente](contraejemplos/representaciones/verify_hits.py) · [Prueba previa](https://github.com/lefttosolve2/open-math-agents/pull/44055/files)

### A371822

**Contraejemplo con Lean y C++.** La fila 17 obtenida por la regla voraz contiene 710 de las 720 pautas de longitud 6. Lean certifica una pauta ausente en esa fila y en su reverso. El programa C++ reconstruye la fila y verifica las 57 120 posibles continuaciones que al eliminar tres etiquetas dejan una rotación de la fila 14 publicada. De ellas, 6044 contienen las dos pautas monótonas y ninguna contiene las 720 pautas.

[Entrada](https://oeis.org/A371822) · [Lean](contraejemplos/permutaciones/A371822.lean) · [C++](contraejemplos/permutaciones/verify_A371822.cpp)

### A073642

**Contraejemplo en Lean con logaritmo natural.** La suma de las posiciones de los bits activos, empezando en cero, da `a(11) = 4 > 11/(2 ln 11)`. Falla así la cota propuesta para n > 10. La nota deduce además la constante impuesta por las sumas parciales en potencias de dos. [Left to Solve](https://lefttosolve.com/p/oeis-a073642) demuestra otra identidad, la de Yanev, para esta sucesión.

[Entrada](https://oeis.org/A073642) · [Nota](contraejemplos/binario/A073642.md) · [Lean](contraejemplos/binario/A073642.lean)
