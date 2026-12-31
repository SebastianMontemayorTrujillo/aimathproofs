# Problemas para investigar

[Resultados de la colección](README.md) · [Informe y antecedentes](Informe.md)

Estas propuestas distinguen los resultados ya obtenidos de los pasos pendientes. Los dos primeros problemas figuraban sin solución completa en Left to Solve el 31 de diciembre de 2026. Conviene revisar las fichas antes de empezar porque los pasos pendientes pueden cambiar.

## A275972 · Particiones con todas las sumas distintas

**El problema.** La [clasificación de A365658](Informe.md#a365658) usa las sumas que produce cada partición. [A275972](https://oeis.org/A275972) exige además que las partes sean distintas y que dos subconjuntos diferentes nunca sumen lo mismo. Si `a(n)` cuenta esas particiones de n, se conjetura que `a(n) < a(n+1)` exactamente cuando n es par positivo.

**Experimento reproducible.** El [programa](exploracion/A275972.py) añade las partes en orden creciente. Si las sumas que ya se podían formar coinciden con alguna que usa la nueva parte, descarta esa rama. Desde la raíz, con Python 3.10 o posterior, este comando imprime un CSV con el total y el desglose por número de partes.

```sh
python3 -I oeis/exploracion/A275972.py
```

Los 41 totales de 0 a 40 coinciden con la [tabla de OEIS](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A275/A275972.seq#L2-L8). Para n = 37, 38 y 39 hay respectivamente **11, 8 y 22** particiones de cinco partes. Se necesitan 32 sumas distintas, contando el cero, por lo que cinco partes requieren n ≥ 31 y seis requieren n ≥ 63.

**Avance.** La [demostración para cinco partes](A275972/README.md) prueba en Lean las dos comparaciones con los vecinos impares para todo total par positivo. Incluye una versión reforzada de la [estimación de H1 demostrada por @mjkang-estrella](https://github.com/lefttosolve2/open-math-agents/blob/bc6001abb27fedf2fcebe339a33b5b481c1254d2/proofs/oeis-a275972.R1.H3.R1.H1.lean). Para todos los tamaños juntos, Lean verifica la conjetura original en `0 ≤ n ≤ 80`.

**Qué falta.** Para la [conjetura completa](https://lefttosolve.com/p/oeis-a275972), los pasos [R1.H2](https://lefttosolve.com/p/oeis-a275972.R1.H2) y [R1.H3](https://lefttosolve.com/p/oeis-a275972.R1.H3) comparan el total de todas las particiones de más de cuatro partes. Tras separar las de cinco, queda controlar las de seis o más. Por ejemplo, [R1.H3.R1.H2](https://lefttosolve.com/p/oeis-a275972.R1.H3.R1.H2) pide comparar su número en cada total par positivo con el del impar anterior. El resultado [R2.H1](https://lefttosolve.com/p/oeis-a275972.R2.H1) ya cubre los totales pares `n ≥ 512k·3^k` para cada tamaño fijo `k ≥ 3`. La [prueba para seis o más partes](A275972/SixPlus.md) compara el total par con el impar anterior hasta 126 y, para cada `k ≥ 7`, cubre `n ≤ 2^k+10` en ese tamaño. El siguiente objetivo es probar que, al borrar la mayor de seis partes, hay al menos tantos conjuntos que admiten solo la extensión impar como conjuntos que admiten solo la extensión par. El primer par que falta en el recuento directo es 128.

## A390107 · Una cota para la coprimalidad

[OEIS](https://oeis.org/A390107) pide, para cada n positivo, algún entero positivo m con `m² ≤ 3n+4` tal que `m(n−1)+1` y el coeficiente binomial `C(mn²,mn)` sean coprimos. La [entrada](https://github.com/oeis/oeisdata/blob/68e507827919acaee9083f6f70bef6baa912ae51/seq/A390/A390107.seq#L5-L7) informa de una comprobación hasta 30 000. En [Left to Solve](https://lefttosolve.com/p/oeis-a390107) el [tramo hasta 1000](https://lefttosolve.com/p/oeis-a390107.R1.H1) ya tiene prueba formal. [R1.H2](https://lefttosolve.com/p/oeis-a390107.R1.H2) pide cubrir todo n > 1000.

**Siguiente paso.** Formalizar el tramo 1001 a 1100 sin calcular los coeficientes binomiales. El [lema público `prime_witness`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a390107.R1.H2.R1.lean#L15-L18) garantiza la coprimalidad si `2 ≤ m ≤ n` y `m(n−1)+1` es primo. Probar los m en orden creciente, respetando la cota, y certificar un testigo por cada n. Por ejemplo, para `n = 1074` sirve `m = 30`, pues `900 ≤ 3226` y `30·1073+1 = 32191` es primo. Este ejercicio no cubre el [caso sin candidatos primos](https://lefttosolve.com/p/oeis-a390107.R1.H2.R1.H1).

## A081863 · Completar una formalización local

La [nota](contraejemplos/binomiales/A081863.md#cuáles-son-los-contraejemplos) contiene un argumento general en prosa. El [archivo Lean](contraejemplos/binomiales/A081863.lean) prueba el contraejemplo con exponente 561. Un primer objetivo es demostrar, para `m = 2n+1` y `n ≥ 1`, que `Common n m` implica `t^m ≡ t (mod m)` para todo t impar positivo. La inducción resta la contribución de los divisores propios de t. Esto ampliaría el certificado de esta colección.
