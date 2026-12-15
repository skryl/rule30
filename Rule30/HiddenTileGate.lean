import Rule30.HiddenTileApproach

/-!
The travelling front reaches a previously hidden tile. A small table
checks its readout, including the unseen incoming high bit at every
step. Before the final tick, the pair below the tile has exactly the
same first bit and OR as the undisturbed carrier.
-/
namespace Rule30.HiddenTile.Gate
open Ruler (frame)

def width (t : Nat) := 33-5*t/4

def table : Bool → Nat → List Nat
  | false, 0 => [3308038989,7603006285]
  | false, 1 => [921949370,3069433018]
  | false, 2 => [688794565,1225665477,1762536389]
  | false, 3 => [399094838,935965750,1070183478]
  | false, 4 => [4148009,138365737]
  | false, 5 => [2145527,69254391,102808823]
  | false, 6 => [3720072,28885896,37274504,54051720]
  | false, 7 => [2536046,4633198,15118958,19313262,21410414,27701870]
  | false, 8 => [1920977,3493841,4018129,6115281,7688145,8212433]
  | false, 9 => [178221,702509,1226797,2275373,2799661,3323949]
  | false, 10 => [214578,869938,1001010,1263154,1394226,1787442,1918514,2049586]
  | false, 11 => [46511,177583,308655,570799,701871,964015]
  | false, 12 => [51792,84560,182864,215632,248400]
  | false, 13 => [15852,48620,81388,114156]
  | false, 14 => [8723,16915,41491,49683,57875]
  | false, 15 => [7070,13214,15262,23454,29598,31646]
  | false, 16 => [1137,3697,5233]
  | false, 17 => [461,1869,2509,2893,3917]
  | false, 18 => [186,314,1210,1338,1850]
  | false, 19 => [197,229,485,709,741,965,997]
  | false, 20 => [30,54,158,182]
  | false, 21 => [17,41,73,81,105,113]
  | false, 22 => [13,23,29,45,55,61,63]
  | false, 23 => [0,2,8,10,18,24,26]
  | true, 0 => [3454839629,7749806925]
  | true, 1 => [974378170,3121861818]
  | true, 2 => [631122885,1167993797,1704864709]
  | true, 3 => [510768182,913421366,1047639094]
  | true, 4 => [30231337,164449065]
  | true, 5 => [20626679,87735543,121289975]
  | true, 6 => [15025032,31802248,48579464,65356680]
  | true, 7 => [2011758,10400366,18788974,27177582]
  | true, 8 => [1134545,5328849,7426001]
  | true, 9 => [899117,1947693,2996269,4044845]
  | true, 10 => [149042,673330,1197618,1721906]
  | true, 11 => [259503,390575,783791,914863,1045935]
  | true, 12 => [2640,133712]
  | true, 13 => [3564,69100,101868]
  | true, 14 => [2579,27155,35347,51731]
  | true, 15 => [3486,5534,15774,19870,21918,28062]
  | true, 16 => [625,2673,4721,6769]
  | true, 17 => [973,1485,3021,3533,4045]
  | true, 18 => [58,570,1082,1594]
  | true, 19 => [37,421,549,805,933]
  | true, 20 => [62,94,190,254]
  | true, 21 => [1,33,65,97]
  | true, 22 => [1,25,33,49,57]
  | true, 23 => [1,7,13,17,23,25]
  | _, _ => []

def raw (b : Bool) : Nat := 12*2^28 + clock b 9 * 4 + (clock false 9 >>> 24)

def Cold (x : Row) (j : Int) (t : Nat) : Prop :=
  x j=lane false t (-2) ∧ (x j || x (j+1))=(lane false t (-2) || lane false t (-1))

def Seen (x : Row) (j : Int) (b : Bool) (t : Nat) : Prop :=
  ∃ p∈table b t, Strip x j (width t) p

theorem init {b : Bool} {x : Row} {j : Int} (h : Strip x j 32 (raw b)) :
    Seen x j b 0 := by
  have z : ∀ e, raw e%2^32∈table e 0 ∧ 2^32+raw e%2^32∈table e 0 := by decide +kernel
  exact h.branch.elim (fun v => ⟨_,(z b).1,v⟩) (fun v => ⟨_,(z b).2,v⟩)

def safe (b : Bool) (t p : Nat) :=
  (p.testBit 0=lane false (t+9) (-2)) ∧
  ((p.testBit 0 || p.testBit 1)=(lane false (t+9) (-2) || lane false (t+9) (-1))) ∧
  (tick (p%2^(width t)))%2^(width (t+1))∈table b (t+1) ∧
  (tick (2^(width t)+p%2^(width t)))%2^(width (t+1))∈table b (t+1)

instance (b : Bool) (t p : Nat) : Decidable (safe b t p) := by unfold safe;infer_instance

theorem check : ∀ b, ∀ t : Fin 23, ∀ p ∈ table b t.val, safe b t.val p := by
  decide +kernel

theorem go {b : Bool} {x : Row} {j : Int} {t : Nat} (h : Seen (frame x t) j b t) (ht : t<23) :
    Cold (frame x t) j (t+9) ∧ Seen (frame x (t+1)) j b (t+1) := by
  obtain ⟨p,hp,g⟩ := h
  obtain ⟨e,f,l,r⟩ := check b ⟨t,ht⟩ p hp
  have low : 2≤width t := by unfold width;omega
  have cut : width (t+1)≤width t+1-2 := by unfold width;omega
  constructor
  · have a : frame x t j=p.testBit 0 := by simpa using g 0 (by omega)
    have c : frame x t (j+1)=p.testBit 1 := g 1 (by omega)
    rw [Cold,a,c]
    exact ⟨e,f⟩
  · exact g.branch.elim (fun v => ⟨_,l,v.next.trim cut rfl⟩)
      (fun v => ⟨_,r,v.next.trim cut rfl⟩)

theorem each {b : Bool} {x : Row} {j : Int} (h : Strip x j 32 (raw b))
    (t : Nat) (ht : t≤23) : Seen (frame x t) j b t := by
  induction t with
  | zero => rw [Ruler.origin];exact init h
  | succ t ih => exact (go (ih (by omega)) (by omega)).2

theorem before {b : Bool} {x : Row} {j : Int} (h : Strip x j 32 (raw b))
    (t : Nat) (ht : t<23) : Cold (frame x t) j (t+9) :=
  (go (each h t (by omega)) ht).1

theorem release {b : Bool} {x : Row} {j : Int} (h : Strip x j 32 (raw b)) :
    frame x 23 j=b := by
  obtain ⟨p,hp,w⟩ := each h 23 (by decide)
  have v : ∀ c, ∀ q∈table c 23, q.testBit 0=c := by decide +kernel
  have g := w 0 (by decide)
  rw [v b p hp] at g
  simpa using g

end Rule30.HiddenTile.Gate
