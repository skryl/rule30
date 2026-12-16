import Rule30.TagRelaySixteen

/-! The moving four-bit packet has a fixed finite launch board.
A single pair of periodic tails works at all observation distances.
The receiver may replace the lower tape beyond its boundary. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Four (Nibble digits shell Store)
open Rotor.Front.Pair.Compass (stock bit)
open Rule30.Packet (Has evolve)
open Transit (Sent Contact)

def Prepared (x : Row) (n : Nat) (i : Nibble) :=
  98≤n ∧ (∀j,plan.rail n-2≤j → j<0 → x j=west j) ∧ Has x 0 817 (input i)

def point (x : Row) (n k : Nat) := run x (974+10*n+9*k) (↑n-159+11*↑k)
def install (i : Nibble) : Row := fun j =>
  if j<0 then west j else (input i).testBit j.toNat

variable {x : Row} {i j : Nibble} {n k : Nat}

theorem Prepared.sent (h : Prepared x n i) : Sent plan x n i := by
  let y : Row := fun j => if j<0 then west j else x j
  have g : Trigger y i := by
    refine ⟨fun j l => if_pos l,?_⟩
    intro k l
    rw [h.2.2 _ l]
    simp [y,show ¬(k:Int)<0 by omega]
  refine ⟨h.1,y,g.entered,?_⟩
  intro j u
  unfold y
  split
  · exact h.2.1 _ u ‹_›
  rfl

theorem Prepared.delivered (h : Prepared x n i) (W : Nat) :
    Contact (plan.port x n W) W (delay i) := h.sent.contact W

theorem Prepared.first (h : Prepared x n i) (k : Nat) (l : k≤delay i) :
    point x n k=decide (k<delay i) := by
  have z := h.sent.first k l
  change Ruler.frame x (974+10*n+9*k) (-1133-9*↑n+2*↑k)=_ at z
  rwa [Ruler.frame,show (-1133-9*↑n+2*↑k:Int)+↑(974+10*n+9*k)=↑n-159+11*↑k by omega] at z

theorem Prepared.unique (h : Prepared x n i) :
    (point x n k=false ∧ ∀r<k,point x n r=true) ↔ k=delay i := by
  constructor
  · rintro ⟨a,b⟩
    by_cases l : k≤delay i
    · rw [h.first _ l,decide_eq_false_iff_not] at a
      omega
    have z := b (delay i) (by omega)
    simp [h.first _ (Nat.le_refl (delay i))] at z
  intro e
  subst k
  constructor
  · simp [h.first _ (Nat.le_refl (delay i))]
  intro r l
  exact (h.first r (by omega)).trans (decide_eq_true l)

/-- The launch row displays the same four raw bits as the original
Holly Four store before any eastward transport. -/
theorem Prepared.visible (h : Prepared x n i) :
    run x 1 1=(digits i).val.testBit 3 ∧ run x 1 7=(digits i).val.testBit 2 ∧
    run x 1 19=(digits i).val.testBit 1 ∧ run x 1 26=(digits i).val.testBit 0 := by
  have e : ∀r : Nibble,
      (evolve (input r) 1).testBit 0=(digits r).val.testBit 3 ∧
      (evolve (input r) 1).testBit 6=(digits r).val.testBit 2 ∧
      (evolve (input r) 1).testBit 18=(digits r).val.testBit 1 ∧
      (evolve (input r) 1).testBit 25=(digits r).val.testBit 0 := by decide +kernel
  have a := h.2.2.after (m:=26) 1 (by decide)
  obtain ⟨b,c,d,f⟩ := e i
  exact ⟨(a 0 (by decide)).symm.trans b,(a 6 (by decide)).symm.trans c,
    (a 18 (by decide)).symm.trans d,(a 25 (by decide)).symm.trans f⟩

theorem installed (i : Nibble) : Trigger (install i) i := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro r _
  simp [install,show ¬(r:Int)<0 by omega]

theorem same (i j : Nibble) (u : Int) (l : u<0 ∨ 30≤u) :
    install i u=install j u := by
  unfold install
  split
  · rfl
  have a : 30≤u.toNat := by omega
  simp [input,Plan.Packed.join,Nat.testBit_and,Nat.testBit_or,
        show ¬u.toNat<30 by omega]

theorem ready (i : Nibble) (l : 98≤n) : Prepared (install i) n i :=
  ⟨l,fun j _ b => (installed i).1 j b,(installed i).2⟩

theorem different (p : Prepared x n i) {z : Row} (q : Prepared z n j)
    (l : i≠j) : ∃k≤19,point x n k≠point z n k := by
  have a := range i
  have b := range j
  have c : delay i≠delay j := fun u => l ((distinct _ _).mp u)
  refine ⟨min (delay i) (delay j),by omega,?_⟩
  rw [p.first _ (by omega),q.first _ (by omega)]
  simp only [ne_eq,decide_eq_decide]
  omega

end Rule30.TagRelay.Sixteen

namespace Rule30.TagRelay.Sixteen
open HiddenTile.Holly.Home.Four (Nibble)
open Rotor.Front.Pair.Compass (bit stock)

def background : Period := ⟨List.ofFn (fun r : Fin 101 => bit (-59-r.val)),
  by rw [List.length_ofFn];decide⟩
def code (label : List Bool → Nibble) : Encoding where
  left := background
  right := ⟨[false],by decide⟩
  start := fun _ => -64
  data := fun w => List.ofFn (fun r : Fin 175 => install (label w) (-64+r.val))

theorem size (label : List Bool → Nibble) (w : List Bool) :
    ((code label).data w).length=175 := by rw [code,List.length_ofFn]

private theorem outside (i : Nibble) (k : Nat) (l : 111≤k) :
    (input i).testBit k=false := by
  have a : input i<2^111 := by
    clear k l
    decide +revert +kernel
  have e := congrArg (fun z : Nat => z.testBit k) (Nat.mod_eq_of_lt a)
  change (input i % 2^111).testBit k=(input i).testBit k at e
  rw [Nat.testBit_mod_two_pow] at e
  simp [show ¬ k<111 by omega] at e
  exact e

theorem physical (label : List Bool → Nibble) (w : List Bool) :
    (code label).row w=install (label w) := by
  funext j
  rw [Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i l
    rw [install,if_pos (by omega),west,if_pos l,stock]
    simp only [background,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    exact bit.same (by omega)
  split
  · rw [show -64+↑(j- -64).toNat=j by omega]
  rw [install,if_neg (by omega),outside _ _ (by omega)]
  simp [Period.read]

theorem encoded (label : List Bool → Nibble) (w : List Bool) {n : Nat} (l : 98≤n) :
    Prepared ((code label).row w) n (label w) := by
  rw [physical]
  exact ready _ l

end Rule30.TagRelay.Sixteen
