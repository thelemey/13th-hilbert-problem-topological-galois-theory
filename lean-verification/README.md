# Lean-верификация записок о септике

**[План по всем 46 запискам](PLAN.md)** · **[Указатель разделов и результатов](INDEX.md)** · [Модули Lean](Septic)

Формализация продолжается. Число модулей и явно объявленных публичных теорем выводит сценарий проверки. Пока ни одна записка не отмечена как проверенная целиком. Открытая задача о существовании допустимой башни остаётся открытой.

## Септика с независимыми коэффициентами

Начать чтение можно с [`Generic.model`](Septic/GenericSeptic.lean) и [определения `Criteria`](Septic/SepticCriterion.lean). Для произвольного поля $k$ характеристики нуль в $\Omega=\overline{k(a,b,c)}$ строятся три независимых параметра и все семь различных корней многочлена

$$f(T)=T^7+aT^3+bT^2+cT+1.$$

Положим $\delta=\prod_{i<j}(x_j-x_i)$, $\Delta=\delta^2$, $K=k(a,b,c,\delta)$, $L=K(x_1,\ldots,x_7)$. Проверено, что $\Delta\in k(a,b,c)$, любой выбор $\sqrt{\Delta}$ даёт то же поле $K$, а $\operatorname{Gal}(L/K)$ действует на корнях в точности как $A_7$. В [`oriented_irreducible`](Septic/SepticGroup.lean) доказана неприводимость $f$ над $K$.

Ключевой шаг доказательства состоит в том, что любая упорядоченная тройка различных корней образует базис трансцендентности $\Omega/k$. Автоморфизм, переводящий её в другую тройку, фиксирует коэффициенты, поскольку они однозначно восстанавливаются из трёх уравнений. Тройная транзитивность на семи метках даёт все чётные перестановки. Условие фиксации $\delta$ исключает нечётные.

В `Generic.model` разрешимость равносильна каждому из пяти условий ниже и в следующих разделах. Это получение одного корня, зависимость трёх значений, исчезновение внешнего произведения, индекс направления шесть и существование семейства над поверхностью. Для последних четырёх условий разрешено подобрать подготовительный этап с неизменной группой. Доказательство не устанавливает существования такого этапа.

## Критерий для всей башни

[`tower_iff_polynomial`](Septic/TowerCriterion.lean#L68) проверяет следующий результат §§4–5 записки 39. Пусть в общем поле $\Omega$ заданы $k\subset K\subset L$, расширение $L/K$ галуа и его группа отождествлена с $A_7$, действующей на семи различных элементах $x_i$ стандартными перестановками. Фиксируем любую тройку различных меток. Тогда равносильны три условия.

- Допустимая башня над $K$ содержит всё $L$ на последнем этапе.
- Допустимая башня содержит один заранее выбранный $x_i$.
- Существует допустимый этап $E$ с $E\cap L=K$ и многочлен $P\in E[T]$ степени от 1 до 6, у которого значения на фиксированной тройке алгебраически зависимы над $k$.

В характеристике нуль [`tower_iff_wedge`](Septic/SepticWedge.lean) заменяет последнее условие равенством

$$dP(x_{i_1})\wedge dP(x_{i_2})\wedge dP(x_{i_3})=0 \quad\text{в}\quad \bigwedge^3_\Omega \Omega^1_{\Omega/k}.$$

Здесь дифференцируются значения $P(x_i)$ вместе с коэффициентами $P$. Вложение поля в большее поле сохраняет и отражает исчезновение формы по `wedge_zero_map`.

В абстрактном критерии группа Галуа и её действие задаются в начале. Для септики эти данные даёт [`septic_group`](Septic/SepticGroup.lean). На промежуточных этапах они выводятся из условия о пересечении. В последнем случае к найденному этапу достаточно добавить один допустимый шаг, чтобы получить $EL$.

## Полевой критерий из записки 39

В [`drops_iff_polynomial`](Septic/OneStep.lean#L82) доказана эквивалентность для расширения Галуа $M/E$ с заданным изоморфизмом $A_7\simeq\operatorname{Gal}(M/E)$ и семью различными элементами $x_i$, переставляемыми согласно меткам. Поле $k$ лежит в $E$, а объемлющее поле $\Omega$ содержит $M$.

1. В $\Omega$ можно присоединить к $E$ элемент $u$, алгебраический над некоторым $F\subseteq E$ с $\operatorname{trdeg}_k F<3$, так что $E(u)\cap M\ne E$.
2. В $M$ есть устойчивое подполе степени трансцендентности над $k$ меньше трёх с точным действием $A_7$.
3. Для любой заранее выбранной тройки меток существует $P\in E[T]$ степени от 1 до 6, для которого соответствующие три значения $P(x_i)$ алгебраически зависимы над $k$.

При выполнении этих условий можно выбрать один допустимый шаг, дающий всё $M$. В [доказательстве спуска](Septic/StepDescent.lean#L73) первый шаг заменяется так. Если $z\in E(u)\cap M$ и $z\notin E$, то $z=P(u)$ с $\deg P<[E(u):E]$. Над $M$ многочлен $P(T)-z$ понижает степень минимального многочлена $u$. Поэтому хотя бы один коэффициент нового минимального многочлена лежит вне $E$. Он алгебраичен над прежним $F$ как коэффициент унитарного делителя унитарного многочлена над $F$.

## Первые интегралы и индекс направления

Для записки 42 положим $C=E^\delta$, $D=M^d$, где $d$ продолжает ненулевое $k$-дифференцирование $\delta$ поля $E$. Выберем любое промежуточное поле $A/E$ степени семь, например $A=E(x_i)$. В [ConstantTrace](Septic/ConstantTrace.lean) определён индекс

$$s_\delta=\dim_C\{z\in A\mid d z=0,\ \operatorname{Tr}_{A/E}(z)=0\}.$$

В Lean сначала берётся $A\cap D$, затем ядро ограничения следа со значениями в $C$. Теорема `directionIndex_spec` проверяет равносильность этих двух описаний.

- Если $D=C$, то $s_\delta=0$.
- Если $D\ne C$, то $M=ED$, ограничение отождествляет группы Галуа $M/E$ и $D/C$, а $[A\cap D:C]=7$. След на константах сюръективен, откуда $s_\delta=6$.

[Дихотомия](Septic/Directions.lean) использует только характеристику нуль и заданную группу Галуа $A_7$. При $\operatorname{trdeg}_k E=3$ сжатие равносильно существованию направления с индексом шесть. [Критерий для башни](Septic/TowerDirections.lean) проверяет существование такого направления на некотором допустимом этапе с $E\cap L=K$ при $\operatorname{trdeg}_k K=3$. Здесь направление разрешено выбирать заново.

## Система из шести уравнений

В [§2 записки 42](../notes/septic/42-directions.tex) берём промежуточное поле $A/E$ степени семь в конечном расширении Галуа $M/E$ характеристики нуль. Пусть $\partial$ продолжено с $E$ на $M$. В [`system_of_basis`](Septic/SepticSystem.lean) доказано, что в любом базисе бесследовой части $A^0$ матрица $B$ дифференцирования задаёт систему

$$\partial u+B u=0,\qquad u\in E^6,\qquad \dim_{\ker\partial|_E}\mathrm{Sol}=s_\partial.$$

Для корня септики [`septic_system`](Septic/SepticSystem.lean) даёт столбцы этой матрицы в базисе $x^j-\mathrm{Tr}(x^j)/7$ через производные трёх коэффициентов. [`gauge_change`](Septic/ConnectionChange.lean) выводит формулу $\partial P+BP=PB'$ при смене базиса.

Если $s_\partial=6$, шесть решений можно выбрать линейно независимыми над $E$. В [`horizontal_basis`](Septic/HorizontalBasis.lean) достаточно даже $s_\partial>0$. Ненулевая бесследовая константа порождает $A/E$ в силу простоты степени. Её центрированные степени являются константами и образуют базис.

## Смена базы в фиксированном направлении

[`fixed_direction`](Septic/FixedDirection.lean) проверяет формулы (1) и (3) записки 42. Пусть $M/E$ имеет группу Галуа $A_7$, $F/E$ конечно, $F\cap M=E$ и $P=MF$. Эти поля заданы вложениями с условиями на пересечение и порождение. Из одного дифференцирования $\delta$ поля $E$ получаются согласованные продолжения на $M,F,P$. Для полей степени семь над $E$ и $F$ индексы либо равны, либо происходит скачок $0\to6$. Во втором случае для $C=E^\delta$, $C'=F^\delta$, $N$ нормального замыкания $F/E$ доказаны оба ограничения

$$2520[C':C]\mid [F:E],\qquad M\subseteq N.$$

У этих утверждений есть два коротких доказательства, не требующих выбора диагонали из §3.

1. В конечном расширении дифференциальных полей степень расширения констант делит полную степень. В случае скачка $M^\delta=C$ и $[P^\delta:C']=2520$. Поэтому $2520[C':C]=[P^\delta:M^\delta]\mid[P:M]=[F:E]$.
2. Пусть $\Omega$ — алгебраическое замыкание $P$ и $\bar C$ — алгебраическое замыкание $C$ в $\Omega$. Тогда $M\subseteq N\bar C$. Из регулярности $M/C$ каждый автоморфизм $M/E$ продолжается на $\Omega$ с тождественным действием на $\bar C$. Такое продолжение коммутирует на $N\bar C$ с любым автоморфизмом над $N$, поскольку оба сохраняют каждое из двух полей и на каждом поле один из них действует тождественно. Значит, действие над $N$ на $M$ лежит в центре $A_7$ и тривиально.

В [`invariant_bad_iff`](Septic/BadDescent.lean) проверена формула (4) для нормального $F/E$. Прямая индекса шесть наверху инвариантна относительно $\operatorname{Gal}(F/E)$ тогда и только тогда, когда после умножения на ненулевой скаляр её представитель продолжает направление индекса шесть снизу. Это ограничение не запрещает новые направления без инвариантности.

## Минимальное поле направления

Пусть $P=MF$, $F\cap M=E$ и нормальное замыкание $F/E$ не содержит $M$. Если $\eta$ на $F$ имеет индекс шесть для $P/F$, положим

$$J_0=E\big(\eta(a)/\eta(b)\mid a,b\in E,\ \eta(b)\ne0\big).$$

[`minimal_line_iff`](Septic/MinimalLine.lean) устанавливает для каждого промежуточного поля $E\subseteq J\subseteq F$, что прямая спускается с сохранением индекса на $JM/J$ в точности при $J_0\subseteq J$. В частности, можно взять само $J_0$. Существование допустимого этапа башни с таким полем этим не установлено.

В [`symmetric_directions`](Septic/SymmetricDirections.lean) из отсутствия сжатия внизу, сжатия наверху и описания $F$ как поля одной буквы в расширении с группой $S_d$ выведены три следствия. Старые направления сохраняют индекс нуль, направления индекса шесть существуют, у каждого из них $J_0=F$. Здесь предполагается, что $M$ не содержится в нормальном замыкании $F/E$. Геометрическая конструкция расширений всех достаточно больших степеней в записках 07 и 09 остаётся отдельной задачей.

## Диагональное поле

В [`product_group`](Septic/ProductGroup.lean) проверена формула (2). Для $C\subseteq K'\subseteq D$ и $M/E$ с $C\subseteq E$ используются модель $T\simeq M\otimes_C D$, регулярность $E/C$ и конечные расширения Галуа $M/E$ и $D/K'$. Тогда

$$\operatorname{Gal}(T/EK')\simeq\operatorname{Gal}(M/E)\times\operatorname{Gal}(D/K').$$

В случае скачка берём $K'=F^\delta$, $D=(MF)^\delta$. В [`jump_diagonal`](Septic/JumpDiagonal.lean) построено $T=MD\subseteq MF$. Группа $\operatorname{Gal}(MF/F)$ действует на $T$ и изоморфно проектируется на каждую из двух групп. Поле её неподвижных элементов $R$ равно $T\cap F$, причём $[R:E]=2520[K':C]$, $R\cap M=E$ и $RM=T$.

Обратное построение [`diagonal_jump`](Septic/DiagonalJump.lean) начинается с нулевого индекса и **заданного** конечного расширения $K'/C$ с $A_7$-расширением $D/K'$. В этом случае существует $R$ указанной степени со скачком до шести. При $K'=C$ получается степень 2520. Конструкция не доказывает существование $D$ над каждым полем констант или допустимость перехода к $R$ как шага башни.

## Функция на кривой и общий свидетель

В [`curve_obstruction`](Septic/CurveObstruction.lean) доказана теорема 5 записки 42. Если внизу нет направлений индекса шесть, нормальное замыкание $F/E$ не содержит $M$, а в $MF$ дано поле кривой с точным действием группы, то для каждой непостоянной функции $u$ этой кривой отображение $\partial\mapsto\partial u$ инъективно над $E$. При $\operatorname{trdeg}_k E=3$ отсюда следуют $du\wedge dt\wedge dh\ne 0$ для каждой независимой пары $t,h\in E$ и трансцендентность $u$ над любым подполем не более чем двух параметров.

[`cubic_example`](Septic/CubicExample.lean) показывает, почему одной инъективности мало. Для септики с независимыми коэффициентами над алгебраически замкнутым полем характеристики нуль проверено, что $s^3=c$ задаёт допустимый шаг степени три над $K$ и $u=a+bs+s^2\in K(s)$ уже обладает этим свойством.

Для следствия 6 проверены два перехода.

- [`shifts_at_normal_stage`](Septic/ShiftStage.lean) строит один элемент со следом нуль для всех независимых пар на нормальном этапе с полной группой, если нет исходного сжатия и дано устойчивое поле кривой с точным действием. В доказательстве неравенства используется отношение $(u_1-u_2)/(u_1-u_3)$. Оно непостоянно и сохраняется при всех одновременных заменах $u_i\mapsto tu_i+h$, где $t\ne0$.
- [`solution_of_shifts`](Septic/ShiftSolution.lean) выводит разрешимость башней из существования свидетеля на допустимом этапе. Здесь достаточно равенства для одной ненулевой общей кратности и одной тройки.

Для полной эквивалентности ещё нужны отсутствие исходного сжатия и построение подходящего нормального этапа из разрешимости по запискам 02 и 28.

## Почему конечного числа измерений недостаточно

В [`additive_form`](Septic/AdditiveForm.lean) доказано предложение 1 записки 40. Если аддитивная функция трёхформы принимает одно значение на всех образующих, оно нулевое даже для группы значений с кручением. Достаточно умножить образующий на константу $c$ с $c^3=2$.

[`invisible_forms`](Septic/InvisibleForms.lean) доказывает предложение 2 одновременно для всех 210 упорядоченных троек. Пусть у расширения с действием $A_7$ нет сжатия, а поле констант $k$ алгебраически замкнуто. Для каждой тройки можно задать свой конечный список $k$-линейных функционалов на $\Omega^3_{M/k}$. Существует один образующий поля корня, у которого все эти формы ненулевые, а все указанные значения нулевые. То же верно для функций, исчезающих в нуле и полиномиальных на каждом конечномерном подпространстве. Условие отсутствия сжатия используется только для ненулевости самих форм.

При общем числе измерений $m$ берём $y=(\sum_{j=0}^m c_j t^j)u$ с $u$ вне основания и $t$ трансцендентным над $k$ в основании. Внешнее произведение разворачивается в кубическую сумму. В [`common_zero`](Septic/CommonZero.lean) из теоремы Гильберта о нулях и теоремы Крулля о высоте получено ненулевое решение $m$ полиномиальных уравнений от $m+1$ переменных, имеющих нулевое решение.

## Точные трёхформы и струи

При $\operatorname{trdeg}_k M=3$ в характеристике нуль построена [внешняя производная](Septic/ExactForm.lean) $\Omega^2_{M/k}\to\Omega^3_{M/k}$. Она единственна среди $k$-линейных отображений, удовлетворяющих

$$d(a\,db\wedge dc)=da\wedge db\wedge dc.$$

В частности, для формы каждого образующего предъявлен явный прообраз. Конструкция использует попарную коммутативность координатных дифференцирований. [`top_pullback`](Septic/TopPullback.lean) и `top_pullback_injective` отдельно проверяют единственность и инъективность отображения старших форм при алгебраическом расширении в любой конечной степени трансцендентности.

В [`prescribe_jets`](Septic/JetBranches.lean) проверено предложение 5 записки 40 в аффинной постановке. Кольцо $R$ вложено в $E$, выбран образующий расширения степени семь, его унитарное уравнение имеет коэффициенты в $R$. В конечном наборе различных максимальных идеалов заданы по семь различных простых корней в полях вычетов. Для каждой точки можно независимо выбирать порядок струи. В кольце $R/\mathfrak m^{r+1}$ простые корни однозначно поднимаются методом Ньютона. Решение системы Вандермонда и китайская теорема об остатках дают один многочлен с коэффициентами в $R$ для всех предписанных струй. Чтобы получить образующий, достаточно различных постоянных членов хотя бы в одной точке. [`jet_rule`](Septic/JetRules.lean) выводит постоянство инварианта на таких наборах.

## Сдвиги и оператор центрирования

Для [предложения 7 записки 41](../notes/septic/41-one-shift.tex) построено $E$-линейное действие автоморфизмов на $\Omega^3_{M/k}$. Фиксируем упорядоченную тройку $u$ и выбираем перестановку для каждой замены одной метки. При повторении меток соответствующий оператор нулевой. В [`projector_apply`](Septic/Projector.lean) проверена формула

$$Q=1-\frac17\sum_{i=1}^{3}\sum_{\ell=1}^{7}T_{u[i\gets\ell]},\qquad Q\omega_y=\omega_{y^\circ},\qquad y_i^\circ=y_i-\frac17\sum_j y_j.$$

Сумма семи значений [равна следу](Septic/TraceMean.lean). Проектор убивает добавку из $E$. На $E$-линейной оболочке этих форм доказаны [идемпотентность и независимость от выбора переносов](Septic/ProjectorSpan.lean), а также [совместимость со сменой базы](Septic/ProjectorBase.lean) при согласованном действии. Для $A_7$-расширения с семью размеченными корнями [сжатие равносильно](Septic/ProjectorCriterion.lean) существованию семи различных сопряжённых с $Q\omega_y=0$.

## Три заранее выбранных сдвига

[`three_shifts`](Septic/ThreeShifts.lean) проверяет лемму 2 записки 41 на том же этапе, на котором имеется сжатие. Среди трёх заданных элементов базиса трансцендентности найдётся сдвиг, увеличивающий ранг дифференциалов некоторой бесследовой семёрки с двух до трёх.

Если центрирование сначала даёт ранг один, то дифференциал непостоянного отношения $(y_1-y_2)/(y_1-y_3)$ порождает всю прямую. Отношение сохраняется при умножении на общий ненулевой множитель $t$. Благодаря этому при выборе $dt$ вне прямой ранг становится равным двум. После сдвига на $h$ среднее семи дифференциалов равно $dh$, поэтому выбор $dh$ вне полученной плоскости даёт ранг три.

В [`septic_three_shifts`](Septic/SepticShifts.lean) доказан критерий для всей башни. При алгебраически замкнутом $k$ разрешимость равносильна существованию допустимого этапа с сохранением группы, бесследовой семёрки и $h\in\{a,b,c\}$, для которых $\omega_y=0$ и $\omega_{y+h}\ne0$. Тройку меток можно фиксировать заранее. Выбор одного сдвига заранее, например только $a$, требует дополнительной аргументации.

## Заранее фиксированный сдвиг

В [`external_shift`](Septic/ExternalShift.lean) на этапе с точным полем кривой $D$ и трансцендентным над ним $h$ построена одна бесследовая семёрка, для которой сдвиг на $h$ меняет признак нуля сразу на всех тройках. Непостоянный элемент $D$ и $h$ дополняются до независимой тройки одной из исходных координат. Именно на эту координату умножается центрированная семёрка с кривой.

В [`fixed_shift_of_curve`](Septic/FixedShift.lean) записаны все три утверждения теоремы 1 записки 41. Импликации $1\Rightarrow2\Rightarrow3$ безусловны. Для $3\Rightarrow1$ выделена гипотеза `CurveAfterDrop` о достижимости поля кривой. Геометрическое построение из леммы 3 ещё не проверено. Квантор по образующим записан через инъективные семёрки с тем же действием на метках, след выражен суммой семи значений.

## Двойные отношения

[Лемма 4](Septic/Theta.lean) доказана. Поле нормированной конфигурации имеет степень трансцендентности меньше трёх в точности при $\Theta_y=0$. Тогда это поле даёт сжатие. Из $\omega_y=0$ следует $\Theta_y=0$. При смене нормирующих точек используются однородные координаты, в том числе для точки $(1:0)$. Стабилизатор трёх меток может перевести любую пропущенную метку в седьмую, чего достаточно для проверки одной тройки. Для точности действия достаточно трёхцикла на оставшихся метках и простоты $A_7$.

[`tower_iff_theta`](Septic/ThetaTower.lean) даёт ещё один критерий разрешимости. Достаточно и необходимо исчезновение $\Theta_y$ для некоторой инъективной семёрки на некотором допустимом этапе с полной группой. Получено прямое направление теоремы 6. При неразрешимости $\Theta_y$ и $\Theta_{y^2}$ одновременно ненулевые.

## Почему форма исходного корня ненулевая

[`septic_theta_ne` и `stage_theta_ne`](Septic/SepticTheta.lean) доказывают следствие леммы 4 напрямую. Нулевое значение $\Theta_x$ даёт ненулевое дифференцирование с $Dx_i=u+vx_i+wx_i^2$ одновременно для всех семи корней. Подставим эту скорость в производную $f(X)=X^7+aX^3+bX^2+cX+1$ и вычтем $7(v+wX)f(X)$. [Остаток](Septic/SepticVelocity.lean) имеет степень не выше шести и семь корней. Его коэффициенты при $X^6$, $X^4$ и $1$ равны $7u,-4aw,cu-7v$. Поэтому $u=v=w=0$. Поскольку любая тройка корней образует базис трансцендентности, получаем $D=0$. В этом доказательстве не требуется запрет произвольного сжатия на базе.

## Два ядра в поле образующего

Для [первого ядра](Septic/ThetaKernel.lean) и [второго ядра](Septic/SquareKernel.lean) область определения $J_y$ равна $\operatorname{Der}_k(E,E)$. Проверка идёт в самом поле образующего $A$. Чтобы получить направление над $E$, пересекаем устойчивое поле двойных отношений с $E$. Дифференцирование, убивающее пересечение, после продолжения убивает и все двойные отношения. Единственность коэффициентов квадратичного поля скоростей даёт их спуск в $E$.

При неинъективном $J_y$ обе формы нулевые. При инъективном нуль каждой формы равносилен ненулевому пересечению образа $J_y$ с соответствующей плоскостью. [Пример](Septic/PlaneExample.lean) проверяет, что трёхмерная плоскость $\langle1,y^2,y^4\rangle$ встречает $\langle1,y,y^2\rangle$ и не встречает $\langle y^{-1},y,y^3\rangle$ вне нуля. Вопрос о реализуемости такой плоскости как образа $J_y$ остаётся открытым.

## Две рациональные функции с общим значением

[`two_arrows`](Septic/TwoArrows.lean) проверяет лемму 5 записки 41. Для двух образующих одного поля степени семь после одного допустимого шага степени не выше трёх получены дроби из многочленов степени не выше двух. Общее значение лежит вне нового поля коэффициентов. Оба знаменателя ненулевые, и ни один числитель не пропорционален своему знаменателю. Группа септики сохраняется. [Полевой вариант](Septic/QuadraticLink.lean) не требует наличия башни.

Линейное отображение из девятимерного пространства матриц в поле степени семь имеет как минимум две независимые связи. Если вторая матрица особая, она уже подходит. В противном случае ищем корень определителя на прямой этих связей. Вычитание квадратичного члена сдвигом сводит присоединение корня кубики к двум параметрам. Сохранение группы следует из отсутствия собственных подгрупп $A_7$ индекса меньше семи.

Для полученной матрицы $U$ положим $r_i=\sum_j U_{ij}y^j$. Среди частных $r_i/r_j$ есть значение вне базы, иначе из $\sum_i x^i r_i=0$ следует $U=0$. Ненулевой вектор левого ядра даёт вторую связь между $r_i$. Исключая третью строку, выражаем то же частное как дробь от $x$. Это доказывает требуемое равенство без отдельного выбора разложения матрицы ранга два.

## Семь копий геометрического общего слоя

В [GeometricCriterion](Septic/GeometricCriterion.lean) доказан критерий на уровне полей функций. Для любого поля $A=E(x_i)$ одного корня при $\operatorname{trdeg}_k E=3$ сжатие равносильно существованию $k\subset C\subset E$ степени трансцендентности ровно два над $k$ со следующими свойствами.

- Спектр $E\otimes_C\bar C$ связен.
- Спектр $A\otimes_C\bar C$ несвязен.

Теорема `disconnected_iff_copies` даёт при первом условии эквивалентность второго условия разложению

$$A\otimes_C\bar C \simeq \prod_{i=1}^{7}(E\otimes_C\bar C).$$

Изоморфизм переводит каждый тензор $a\otimes b$ с $a\in E$ в постоянную семёрку с этим значением. Каждая копия справа является полем. В доказательстве учитываются произвольные алгебраические расширения констант в характеристике нуль. Критерий для всей башни записан в `tower_iff_fiber`. Для конечнопорождённого $K/k$ теорема [`tower_iff_curve`](Septic/AffineCriterion.lean) даёт версию с нормальной аффинной кривой над $C$. В ходе доказательства выбирается трансцендентный $t\in E$ с $[E:C(t)]<\infty$ и строится нормализация прямой. Пусть $R$ — её координатное кольцо, $S$ — целое замыкание $R$ в $A$. Тогда $S$ конечно над $R$, а при геометрической связности базы несвязность $\operatorname{Spec}(S\otimes_C\bar C)$ равносильна разложению

$$S\otimes_C\bar C \simeq \prod_{i=1}^{7}(R\otimes_C\bar C).$$

Оно получено через двойственный по следу базис и справедливо для любой нормальной аффинной модели с этим полем функций. В [SurfaceCriterion](Septic/SurfaceCriterion.lean) доказана версия `tower_iff_surface_family`, включающая аффинную модель поверхности. Если $A_0$ — кольцо конечного типа над $k$ с полем частных $C$, то строятся $T$ конечного типа над $A_0$ и конечная $T$-алгебра $U$ с полями частных $E$ и $A$. На общем слое получаются изоморфизмы

$$T\otimes_{A_0}C\simeq R,\qquad U\otimes_T R\simeq S.$$

Это формулировка через коммутативные кольца и спектры. Размерность поля параметров задаётся степенью трансцендентности. Утверждений о каждом замкнутом слое или об отсутствии ветвления на всей модели здесь нет.

## Как воспроизвести проверку

Нужны Git, Lean с Lake (удобно через elan), Python 3.9+ без дополнительных пакетов и доступ к зависимостям при первом запуске. Запускать из клона репозитория.

```sh
cd lean-verification
lake exe cache get $(sed -n 's/^import \(Mathlib\..*\)/\1/p' Septic/*.lean | sort -u)
python3 tools/check.py
```

Версии зафиксированы в [lean-toolchain](lean-toolchain) и [lake-manifest.json](lake-manifest.json). Используются Lean 4.24.0 и Mathlib v4.24.0 (`f897ebcf`). Команда получения кэша выбирает импортированные модули Mathlib. Её можно заменить на `lake exe cache get` для всего кэша.

[Сценарий проверки](tools/check.py) сверяет указатель, наличие всех записок и программ в плане, импорты в [Septic.lean](Septic.lean), выполняет `lake build` и `lake env lean Audit.lean`. Для одной только сборки библиотеки достаточно `lake build`. [Аудит](Audit.lean) обходит транзитивные зависимости деклараций импортированных модулей `Septic`, включая приватные и автоматически созданные. Разрешены только `propext`, `Classical.choice` и `Quot.sound`. Аудит проверяет аксиомы, а соответствие математической формулировки тексту требует отдельной сверки.

## Что уже проверяет ядро Lean

Все имена ниже находятся в пространстве `Septic` или указанном подпространстве. Ссылки на формулировки и исходные строки TeX собраны в [указателе](INDEX.md).

| Записки | Код | Доказанный фрагмент и ограничения |
| --- | --- | --- |
| 39 §1 | [SmallCycles](Septic/SmallCycles.lean), [TripleGroup](Septic/TripleGroup.lean) | `alternating_of_triple`. Подгруппа, транзитивная на упорядоченных тройках семи точек, содержит всю знакопеременную группу. |
| 39 §§1, 4 | [RootMotion](Septic/RootMotion.lean), [RootLabels](Septic/RootLabels.lean), [RealizationGroup](Septic/RealizationGroup.lean) | `triple_basis`, `separable_septic`, `exists_labels`, `even_motion`. Действие на всех семи корнях в алгебраически замкнутом поле степени трансцендентности три. |
| 39 §1 | [VandermondeSign](Septic/VandermondeSign.lean), [LabelField](Septic/LabelField.lean), [SignedAction](Septic/SignedAction.lean), [OrientedBase](Septic/OrientedBase.lean) | `delta_fixed_iff`, `label_splitting`, `discriminant_descends`, `oriented_sqrt`, `oriented_realizes`. Дискриминант унитарного многочлена определён произведением квадратов разностей корней. |
| 39 §§1–5, 42 §1 | [SepticGroup](Septic/SepticGroup.lean), [SepticCriterion](Septic/SepticCriterion.lean), [GenericSeptic](Septic/GenericSeptic.lean) | `septic_group`, `oriented_irreducible`, `septic_criteria` и `Generic.model`. Специализация к трём формальным переменным без гипотезы о группе Галуа. |
| 02, 39 §5 | [Tower](Septic/Tower.lean) | `Step`, `Tower`, монотонность, композиция, `Tower.first_drop` и `Tower.first_drop_of_mem`. Выделяется первое изменение пересечения полей. Его интерпретация через Галуа требует отдельного перехода. |
| 02, 39 §§1–2 | [TowerStep](Septic/TowerStep.lean), [BaseChange](Septic/BaseChange.lean), [Composite](Septic/Composite.lean) | `Step.finite`, `drops_iff_step`, `replace_dropping_step`, `base_change_equiv` и `composite_action`. Изоморфизм группы Галуа после смены базы согласован с действием на корнях. |
| 39 §§4–5 | [Stage](Septic/Stage.lean), [TowerCriterion](Septic/TowerCriterion.lean) | `stage_criterion`, `solvable_iff_one_label` и `tower_iff_polynomial`. Проверены оба направления, в том числе выбор допускаемой подготовительной башни. |
| 03 §6, 24 §2, 39 | [Simple](Septic/Simple.lean) | `order_A7`, `simple_A7`, `one_kernel`, `factor_one`. Для сюръекции на $A_7$ и конечного семейства нормальных подгрупп из включения пересечения в ядро следует включение одной подгруппы в ядро. |
| 39 §4 | [Triples](Septic/Triples.lean) | `moveTriple`, `triple_independence`, `exists_triple`, `triple_criterion` и `tschirnhaus`. Достаточно, чтобы каждая чётная перестановка реализовывалась некоторым автоморфизмом. |
| 39 §4 | [Compression](Septic/Compression.lean) | `separates`, `stable_values`, `compression_of_dependent`. Для точности действия передаётся согласованный гомоморфизм. Разделение значений следует из двойной транзитивности и оценки числа корней многочлена. |
| 39 §§2–4 | [FixedWitness](Septic/FixedWitness.lean), [PolynomialCriterion](Septic/PolynomialCriterion.lean) | `fixed_witness`, `degree_seven`, `polynomial_of_stabilizer`, `compression_iff_polynomial`. Из поля сжатия получен многочлен нужной степени. |
| 02, 39 §2 | [StepDescent](Septic/StepDescent.lean), [SmallField](Septic/SmallField.lean), [OneStep](Septic/OneStep.lean) | `descend_step`, `compression_iff_small`, `drops_iff_compression`, `primitive_of_drop` и `drops_iff_polynomial`. Допускается внешний шаг с присоединяемым элементом вне $M$. |
| 39 §4 | [Jacobian](Septic/Jacobian.lean) | `root_ne_zero`, `implicit_derivative` и `jacobian` дают точную формулу и ненулевой определитель при трёх различных простых корнях и заданных нормированных дифференцированиях. |
| 39 §4, 40 §2, 41–42 | [Wedge](Septic/Wedge.lean), [FractionDerivation](Septic/FractionDerivation.lean), [AlgebraicDerivation](Septic/AlgebraicDerivation.lean), [DifferentialCriterion](Septic/DifferentialCriterion.lean) | `wedge_zero_iff_dependent` для любого конечного набора над полем характеристики нуль. Доказательство строит координатные дифференцирования, продолжает их на поле частных и на произвольное алгебраическое расширение. |
| 39 §§4–5 | [SepticWedge](Septic/SepticWedge.lean) | `root_wedge`, `constant_polynomial_wedge`, `stage_iff_wedge` и `tower_iff_wedge`. Для исходной тройки различных корней достаточно независимости коэффициентов. Простота корней выводится из неё. |
| 02, 39 §1 | [TwoParameters](Septic/TwoParameters.lean) | `step_iff_two_parameters` заменяет произвольное поле аргументов двумя элементами текущего поля. Допускаются повторения и константы. `Tower.trdeg` доказывает неизменность степени трансцендентности. |
| 39 §5, 42 §§1–2 | [Constants](Septic/Constants.lean), [FirstIntegral](Septic/FirstIntegral.lean) | `unique_extension`, `trdeg_constants`, `compression_iff_root_integral`. Сжатие равносильно появлению первого интеграла вне $E$ в поле заранее выбранного корня. |
| 39 §3, 42 §1 | [RestrictGalois](Septic/RestrictGalois.lean), [InvariantFields](Septic/InvariantFields.lean) | `restricted_galois` и `restricted_faithful` для устойчивого подполя. При изоморфизме групп ограничением `degree_intersection` доказывает сохранение степеней всех промежуточных полей. `constants_full` применяет это действие к новым константам. |
| 42 §§1–2 | [ConstantTrace](Septic/ConstantTrace.lean), [Directions](Septic/Directions.lean), [TowerDirections](Septic/TowerDirections.lean) | `trace_derivation`, `directionIndex_dichotomy`, `directionIndex_smul`, `compression_iff_bad_direction` и `tower_iff_bad_stage`. |
| 39 §§2–3 | [SurfaceBase](Septic/SurfaceBase.lean), [RelativeDegree](Septic/RelativeDegree.lean) | `surface_base`, `compression_iff_surface`, `relative_full`, `relative_degree` и `seven_or_one`. Выбор поля $C$ и вычисление относительных степеней. |
| 39 §3 | [RegularTensor](Septic/RegularTensor.lean), [SplitTensor](Septic/SplitTensor.lean), [SevenCopies](Septic/SevenCopies.lean) | `regular_tensor_field`, `split_after_descent` и `seven_copies`. Интерполяция по вложениям и совместимость изоморфизма с отображением на базу. |
| 39 §§2–5 | [ConnectedFiber](Septic/ConnectedFiber.lean), [GeometricCriterion](Septic/GeometricCriterion.lean) | `connected_iff_relative`, `compression_iff_fiber`, `disconnected_iff_copies` и `tower_iff_fiber`. Проверена топологическая связность через идемпотенты и спектр кольца. |
| 39 §§2–3 | [AffineFiber](Septic/AffineFiber.lean), [TraceDescent](Septic/TraceDescent.lean), [Normalize](Septic/Normalize.lean), [AffineCopies](Septic/AffineCopies.lean) | `normal_affine_connected`, `trace_expansion`, `normalization_equiv` и `affine_seven_copies`. Перенос на координатные кольца и их целые замыкания. |
| 39 §§1–5 | [FiniteGeneration](Septic/FiniteGeneration.lean), [CurveModel](Septic/CurveModel.lean), [AffineCriterion](Septic/AffineCriterion.lean) | `Tower.fg`, `one_variable`, `surface_curve_model` и `tower_iff_curve`. Нормальная модель кривой над полем параметров и глобальный критерий при конечной порождённости исходного поля. |
| 02, 39 §§2–3 | [TensorDescent](Septic/TensorDescent.lean), [SubfieldFG](Septic/SubfieldFG.lean) | `tensor_equalizer`, `subfield_fg` и `subfield_model`. Для промежуточного поля конечнопорождённого расширения получена аффинная модель конечного типа над основной базой. |
| 39 §§2–5 | [Spread](Septic/Spread.lean), [SpreadCover](Septic/SpreadCover.lean), [SpreadModel](Septic/SpreadModel.lean), [SurfaceCriterion](Septic/SurfaceCriterion.lean) | `spread_model` и `tower_iff_surface_family`. Продолжение кривой и её конечного накрытия на модели над поверхностью. Для общего слоя проверены локализации, тензорные произведения и поля частных. |
| 42 §§3–4 | [ConstantDegree](Septic/ConstantDegree.lean), [ConstantTower](Septic/ConstantTower.lean), [JumpDegree](Septic/JumpDegree.lean) | `minpoly_coeff`, `degree_dvd`, `tower_degree` и `jump_degree`. Степень расширения констант и делимость при скачке. |
| 42 §§3–4 | [IndependentAction](Septic/IndependentAction.lean), [NormalDescent](Septic/NormalDescent.lean), [NormalGeneration](Septic/NormalGeneration.lean), [JumpNormal](Septic/JumpNormal.lean) | `independent_constants`, `normal_descent` и `jump_obstruction`. Включение в нормальное замыкание через тривиальность центра. |
| 42 §§2–5 | [IndexChange](Septic/IndexChange.lean), [NormalIndex](Septic/NormalIndex.lean), [FixedDirection](Septic/FixedDirection.lean) | `index_change`, `index_eq_normal` и `fixed_direction`. Группа композита и согласованность продолжений выводятся из исходных условий. |
| 42 §5 | [InvariantLine](Septic/InvariantLine.lean), [BadAt](Septic/BadAt.lean), [BadDescent](Septic/BadDescent.lean) | `invariant_line_iff` и `invariant_bad_iff`. Спуск инвариантных прямых дифференцирований и сохранение индекса шесть. |
| 42 §§3–4 | [TensorAction](Septic/TensorAction.lean), [ProductInside](Septic/ProductInside.lean), [ProductAction](Septic/ProductAction.lean), [ProductGroup](Septic/ProductGroup.lean) | `tensor_inside` и `product_group`. Модель композита, точное действие прямого произведения, вычисление неподвижного поля и степени. |
| 42 §3 | [DiagonalField](Septic/DiagonalField.lean), [DiagonalInside](Septic/DiagonalInside.lean), [JumpDiagonal](Septic/JumpDiagonal.lean) | `jump_diagonal`. Для скачка установлены обе проекции действия, описание пересечения и степень диагонального поля. |
| 42 §4 | [DiagonalModel](Septic/DiagonalModel.lean), [DiagonalExistence](Septic/DiagonalExistence.lean), [DiagonalJump](Septic/DiagonalJump.lean) | `diagonal_jump`. Для заданного расширения констант построены диагональное поле и направление индекса шесть. |
| 42 §7 | [DerivativeEvaluation](Septic/DerivativeEvaluation.lean), [CurveConstants](Septic/CurveConstants.lean), [CurveObstruction](Septic/CurveObstruction.lean) | `derivativeEval`, `curve_evaluation_injective` и `curve_obstruction`. Формулы (5) и (6) и исключение всех полей двух параметров. |
| 42 §7 | [CubicMotion](Septic/CubicMotion.lean), [CubicDegree](Septic/CubicDegree.lean), [CubicEvaluation](Septic/CubicEvaluation.lean), [CubicExample](Septic/CubicExample.lean) | `cube_motion`, `cube_degree`, `cubic_injective` и `cubic_example`. Пример над полем с присоединённым квадратным корнем дискриминанта. |
| 41, 42 §8 | [CurveShift](Septic/CurveShift.lean), [CenteredOrbit](Septic/CenteredOrbit.lean), [CommonWitness](Septic/CommonWitness.lean) | `curve_shift_ne` и `common_witness`. Два утверждения о внешних произведениях для каждой пары и каждой тройки с одним общим свидетелем. |
| 42 §8 | [ShiftSolution](Septic/ShiftSolution.lean), [ShiftStage](Septic/ShiftStage.lean) | Переход от поля кривой к свидетелю при отсутствии исходного сжатия и от свидетеля на допустимом этапе к решению. |
| 42 §2 | [TraceBasis](Septic/TraceBasis.lean), [TraceSystem](Septic/TraceSystem.lean), [TraceRestriction](Septic/TraceRestriction.lean), [SystemIndex](Septic/SystemIndex.lean) | Базис, матрица, коммутирование следа с дифференцированием, изоморфизм пространства решений с ядром следа на константах. |
| 42 §2 | [ConnectionChange](Septic/ConnectionChange.lean), [HorizontalBasis](Septic/HorizontalBasis.lean), [SepticSystem](Septic/SepticSystem.lean) | Закон смены базиса, независимость над всем полем и вычисление столбцов для корня септики. |
| 42 §5 | [LineRestriction](Septic/LineRestriction.lean), [LineField](Septic/LineField.lean) | `restrict_from_base`, `normalized_field` и `lineField_minimal`. Усреднение следом даёт критерий спуска прямой через отношения значений на элементах исходного поля. |
| 42 §5 | [BadRestriction](Septic/BadRestriction.lean), [LineIndex](Septic/LineIndex.lean), [SmallComposite](Septic/SmallComposite.lean), [MinimalLine](Septic/MinimalLine.lean) | Включение нормальных замыканий, построение композита и точный критерий спуска с сохранением индекса. |
| 42 §6 | [OldDirections](Septic/OldDirections.lean), [PrimitiveField](Septic/PrimitiveField.lean), [SymmetricDirections](Septic/SymmetricDirections.lean) | Нулевой индекс старых направлений и порождение всего поля одной буквы отношениями каждого нового направления индекса шесть. |
| 40 §2 | [OriginHeight](Septic/OriginHeight.lean), [CommonZero](Septic/CommonZero.lean) | Высота идеала начала координат и лемма об общем ненулевом решении. |
| 40 §2 | [WedgeExpansion](Septic/WedgeExpansion.lean), [GeneratorFamily](Septic/GeneratorFamily.lean), [AdditiveForm](Septic/AdditiveForm.lean) | Полилинейное разложение, семейство образующих и исчезновение аддитивной функции. |
| 40 §2 | [FormTest](Septic/FormTest.lean), [FiniteTests](Septic/FiniteTests.lean), [RootForms](Septic/RootForms.lean), [InvisibleForms](Septic/InvisibleForms.lean) | Полиномиальные и линейные измерения, явные вложения поля корня и общий образующий для всех троек. |
| 40 §2 | [DifferentialBasis](Septic/DifferentialBasis.lean), [TopForm](Septic/TopForm.lean), [FormsExt](Septic/FormsExt.lean) | Базис дифференциалов, спаривание старших форм и проверка равенства отображений на образующих. |
| 40 §2 | [ExteriorDerivative](Septic/ExteriorDerivative.lean), [ExactForm](Septic/ExactForm.lean), [TopPullback](Septic/TopPullback.lean) | Производная двухформы, точность формы образующего, перенос старших форм. |
| 40 §5 | [JetRing](Septic/JetRing.lean), [JetCRT](Septic/JetCRT.lean), [JetGenerator](Septic/JetGenerator.lean) | Обратимость в кольце струй, одновременная интерполяция и степень полученного элемента. |
| 40 §5 | [JetNewton](Septic/JetNewton.lean), [JetBranches](Septic/JetBranches.lean), [JetRules](Septic/JetRules.lean) | Подъём простых корней, общая подстановка и инварианты струй. |
| 40 §5 | [LocalJets](Septic/LocalJets.lean) | Канонический изоморфизм аффинного и локального колец струй. |
| 41 §§1, 11 | [WedgeShift](Septic/WedgeShift.lean), [FormAction](Septic/FormAction.lean), [Centering](Septic/Centering.lean), [SlotAction](Septic/SlotAction.lean) | Формула (1), действие на старшей форме, сумма поправок и нулевой оператор при совпадении меток. |
| 41 §11 | [Projector](Septic/Projector.lean), [TraceMean](Septic/TraceMean.lean), [ProjectorSpan](Septic/ProjectorSpan.lean), [ProjectorBase](Septic/ProjectorBase.lean), [ProjectorCriterion](Septic/ProjectorCriterion.lean) | Предложение 7 и критерий через ядро проектора. |
| 41 §§1–2 | [DifferentialRank](Septic/DifferentialRank.lean), [RankShift](Septic/RankShift.lean), [RatioLine](Septic/RatioLine.lean), [ScaleRank](Septic/ScaleRank.lean) | Критерий ранга, формула (3), дифференциал отношения и увеличение ранга при умножении. |
| 41 §2 | [RankTwo](Septic/RankTwo.lean), [ThreeShifts](Septic/ThreeShifts.lean), [ShiftTower](Septic/ShiftTower.lean), [SepticShifts](Septic/SepticShifts.lean) | Лемма 2, эквивалентность для башни и её специализация к коэффициентам септики. |
| 41 §§1, 4 | [ExternalCoordinate](Septic/ExternalCoordinate.lean), [ExternalShift](Septic/ExternalShift.lean), [FixedShift](Septic/FixedShift.lean) | Выбор третьей координаты, один свидетель для всех троек и теорема 1 с явной геометрической гипотезой. |
| 41 §§5–6, 9 | [CrossRatio](Septic/CrossRatio.lean), [NormalizedPoints](Septic/NormalizedPoints.lean), [CrossAction](Septic/CrossAction.lean), [CrossTriples](Septic/CrossTriples.lean), [Theta](Septic/Theta.lean) | Дробно-линейная инвариантность, формула квадрата для двойного отношения, лемма 4. |
| 41 §§6, 10 | [QuadraticVelocity](Septic/QuadraticVelocity.lean), [SepticVelocity](Septic/SepticVelocity.lean), [SepticTheta](Septic/SepticTheta.lean) | Ядро дифференциала нормировки и прямое доказательство ненулевости формы корня на всех этапах. |
| 41 §9 | [SquareOrbit](Septic/SquareOrbit.lean), [ThetaTower](Septic/ThetaTower.lean) | Квадрат сохраняет семь различных меток. Множитель для обычной формы, глобальный критерий и прямое направление теоремы 6. |
| 41 §10 | [VelocityDescent](Septic/VelocityDescent.lean), [ThetaDirection](Septic/ThetaDirection.lean), [PlaneKernel](Septic/PlaneKernel.lean), [ThetaKernel](Septic/ThetaKernel.lean), [SquareKernel](Septic/SquareKernel.lean), [PlaneExample](Septic/PlaneExample.lean) | Спуск коэффициентов и направления, оба критерия через ядра и пересечения, пример абстрактной плоскости. |
| 41 §§7–8 | [SmallIndex](Septic/SmallIndex.lean), [CubicStep](Septic/CubicStep.lean), [SmallStage](Septic/SmallStage.lean) | Индекс подгруппы, допустимость кубического и квадратичного присоединений, сохранение группы. |
| 41 §§7–8 | [RelationPencil](Septic/RelationPencil.lean), [PencilCubic](Septic/PencilCubic.lean), [PencilExtension](Septic/PencilExtension.lean), [SingularStage](Septic/SingularStage.lean) | Размерность ядра, кубика определителя и ненулевая особая связь после смены базы. |
| 41 §§7–8 | [RelationRatio](Septic/RelationRatio.lean), [CommonRatio](Septic/CommonRatio.lean), [QuadraticLink](Septic/QuadraticLink.lean), [RationalImages](Septic/RationalImages.lean), [TwoArrows](Septic/TwoArrows.lean) | Исключение строки, независимость первых трёх степеней и полная формулировка леммы 5 на допустимом этапе. |
| 11 §3 | [Minors](Septic/Minors.lean) | `Minors.singles`, `pairs`, `triples` и `minor_eq_det` проверяют существование минора со значением $\pm1$ для всех 63 непустых наборов до трёх столбцов матрицы из записки. |
| 15 §§2, 6 | [Elliptic](Septic/Elliptic.lean) | `Cubic.remainder`, `covariant`, `point`. Вычислен кубический остаток и доказано уравнение $Y^2=4X^3-27$ при заданном шестом корне дискриминанта и ненулевых знаменателях. |
| 14, 16, 27–29 | [FinitePart](Septic/FinitePart.lean) | `finiteOrbit_iff`, `finiteOrbit_of_fixed` и `finitePart_eq_fixed`. Для конечномерного линейного действия существует одна нормальная подгруппа конечного индекса с пространством неподвижных векторов ровно $V_{\rm fin}$. |
| 22–23, 31–32, 38 | [Bounds](Septic/Bounds.lean) | `Bounds.multiplicity_gap`, `one_row`, `four_rows`, `component`, `directions` и `sheets`. Арифметические следствия, включая 343, 381 и случай равенства при 14 листах. Геометрические оценки входят в посылки. |
| 40 §§2–3, 41 §§1, 9–11, 42 §7 | [Invariants](Septic/Invariants.lean) | `Invariants.additive_vanishing`, `sylow_indices`, `transfer`, `shift`, `center`, `square_ratio` и `cubic_example`. Это алгебраические шаги. Например, `transfer` требует уже построенных ограничений и переносов. |

## При изменении записок

Сначала выполнить `python3 tools/index.py`. При расхождении изучить изменения в TeX или программах и проверить затронутые типы теорем. После этого изменить план, выполнить `python3 tools/index.py --write` и повторно запустить `python3 tools/check.py`. В указателе учитываются и ненумерованные разделы. Метки утверждений служат для навигации. Они не задают число требуемых доказательств.
