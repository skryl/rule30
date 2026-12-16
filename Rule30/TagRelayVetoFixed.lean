import Rule30.TagRelayVetoPrefix

/-! A direct compiler for the original source tapes. The two gaps
are recovered without side information. Only two raw sites depend on
the two highlighted phase-zero digits. The exterior pair is constant
across all lengths, gaps, choices and feedback depths. -/
namespace Rule30.TagRelay.Veto.Prefix
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date gap
open Ivy.Fifo (Word)
open QueueVeto (pre gap place middle trial)
open Pins (date)
open Rotor.Front.Pair.Compass.Siren (after)

def gapOne (w : Word) := (w.drop 15).findIdx id / 5
def gapTwo (w : Word) := w.length/5-5-gapOne w
def digitOne (w : Word) := w[place (gapOne w)]?.getD false
def digitTwo (w : Word) := w[w.length-5]?.getD false
def turns (q : Nat) (w : Word) := w.length+5+q

def startAt (q : Nat) (w : Word) := Serial.left (date (turns q w))
def span (q : Nat) (w : Word) := (47-startAt q w).toNat
def template (q : Nat) (w : Word) :=
  board (gapOne w) (gapTwo w) (turns q w) (digitOne w) (digitTwo w)
def encode (q : Nat) := Serial.plate (startAt q) (span q) (template q)

theorem parse (r s : Nat) (a b : Bool) :
    let w := seed r s a b
    gapOne w=r ∧ gapTwo w=s ∧ digitOne w=a ∧ digitTwo w=b := by
  have f (n : Nat) (xs : Word) :
      (List.replicate n false++xs).findIdx id=n+xs.findIdx id := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,List.findIdx_cons]
      simp [ih];omega
  have l : gapOne (seed r s a b)=r := by
    rw [gapOne,Veto.split,QueueVeto.left,List.append_assoc]
    change (gap r++a::(middle s++b::QueueVeto.right)).findIdx id/5=r
    rw [gap,f,middle]
    cases a <;> simp [List.findIdx_cons] <;> omega
  have e : (QueueVeto.left r).length=place r := by
    simp [QueueVeto.left,place,pre,gap,QueueVeto.firstBit,QueueVeto.row];omega
  have z : spare r s=place r+1+(middle s).length := by simp [spare,place,middle,gap];omega
  have h := bounds r s
  refine ⟨l,?_,?_,?_⟩
  · rw [gapTwo,l,Veto.width,QueueVeto.size];omega
  · rw [digitOne,l,Veto.split,List.getElem?_append_right (by omega),e,Nat.sub_self];rfl
  rw [digitTwo,Veto.width,Veto.split,List.getElem?_append_right (by omega),e,
    show QueueVeto.size r s-5-place r=(middle s).length+1 by omega,
    List.getElem?_cons_succ,List.getElem?_append_right (by omega),Nat.sub_self]
  rfl

theorem count (r s q : Nat) (a b : Bool) : turns q (seed r s a b)=done r s+q := by
  rw [turns,Veto.width];rfl

private theorem plate (L : Word → Int) (N : Word → Nat) (z : Word → Row)
    (w : Word) (a : N w=(47-L w).toNat)
    (b : ∀k : Nat,z w (L w-1-↑k)=Rotor.Front.Pair.Compass.bit (-↑k))
    (c : ∀j,47≤j → z w j=false) : (Serial.plate L N z).row w=z w := by
  funext j
  rw [Encoding.row]
  simp only [Serial.plate,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rw [Serial.west.read,←b,show L w-1-↑(L w-j-1).toNat=j by omega]
  split
  · rw [show L w+↑(j-L w).toNat=j by omega]
  rw [c _ (by omega)]
  simp [Serial.east,Period.read]

theorem material (q : Nat) (w : Word) : (encode q).row w=template q w :=
  plate (startAt q) (span q) (template q) w rfl (installed _ _ _ _ _).exterior (Pins.blank _ _ _)

theorem actual (r s q : Nat) (a b : Bool) :
    (encode q).row (seed r s a b)=board r s (done r s+q) a b := by
  obtain ⟨i,j,h,l⟩ := parse r s a b
  rw [material,template,i,j,h,l,count]

theorem capacity (r s q : Nat) (a b : Bool) :
    ((encode q).data (seed r s a b)).length≤11649+709278*(done r s+q) := by
  rw [encode,Serial.plate,List.length_ofFn,span,startAt,count]
  unfold Serial.left date anchor period
  omega

theorem common (r s q : Nat) (a b c d : Bool) (j : Int) :
    (encode q).row (seed r s a b) j≠(encode q).row (seed r s c d) j ↔
      (j=36 ∧ a≠c) ∨ (j=38 ∧ b≠d) := by
  rw [actual,actual]
  exact Pins.common _ _ _ _ _ _

theorem fixed (q : Nat) :
    ∃e : Encoding,e.left=Serial.west ∧ e.right=Serial.east ∧ ∀r s a b,
      let w := seed r s a b
      let x := e.row w
      let n := done r s+q
      (e.data w).length≤11649+709278*n ∧ x 36=a ∧ x 38=b ∧
      (∀k,k<n → run x (78+(period*k+66987)) 1184=head (after (beginAt r s a b) k)) ∧
      (∀t,detector.fires (run x t) ↔ hit r s n a b t) ∧
      (∀t,found x t ↔ hit r s n a b t) ∧
      (∀t,Serial.finalDetector.fires (run x t) ↔ t=date n ∧
        Halts CTS.next QueueVeto.p.marked (beginAt r s a b)) := by
  refine ⟨encode q,rfl,rfl,?_⟩
  intro r s a b
  refine ⟨capacity _ _ _ _ _,?_⟩
  rw [actual]
  have g := installed r s (done r s+q) a b
  exact ⟨(Pins.literal _ _ _).1,(Pins.literal _ _ _).2,fun _ => g.read,
    g.spatial,g.vertical,g.release (by omega)⟩

end Rule30.TagRelay.Veto.Prefix
