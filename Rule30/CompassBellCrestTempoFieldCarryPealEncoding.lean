import Rule30.CompassBellCrestTempoFieldCarryPealFixed

/-! One Encoding works for every length, every input and the
same prescribed number of extra cycles. Literal position four
in each 32-letter data block is the only data bit installed. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
open Pulse (Word)
open Recur


open Recur.Tag (reports input)

def west (a : Int) (p : Nat) (h : 0<p) : Period :=
  ⟨List.ofFn fun j : Fin p => quiet (a-1-↑j.val),by rw [List.length_ofFn];exact h⟩
def span (p r : Nat) := p*(r/p+1)
def start (a : Int) (p r : Nat) := a-↑(span p r)
def leftAt (a : Int) (p d : Nat) (v : Word) := start a p (radius v d)
def encode (a : Int) (p : Nat) (h : 0<p) (d : Nat) : Encoding where
  left := west a p h
  right := ⟨[false],by decide⟩
  start w := leftAt a p d (Heads.decode w)
  data w :=
    let v := Heads.decode w
    let j := leftAt a p d v
    List.ofFn fun i : Fin (2-j).toNat => join v d (j+↑i.val)

theorem decoded (v : Word) : Heads.decode (input v)=v := by
  rw [Heads.decode,(Tag.lengths v).1,Tag.first,show (64*v.length+32)/64=v.length by omega,
    input]
  exact Heads.take v _

theorem budget (p r : Nat) (h : 0<p) : r<span p r ∧ span p r≤r+p := by
  rw [span,Nat.mul_succ]
  have := Nat.mod_add_div r p
  have := Nat.mod_lt r h
  omega

theorem western (a : Int) (p : Nat) (h : 0<p)
    (r : ∀i<a,quiet (i-↑p)=quiet i) (u : Nat) :
    (west a p h).read u=quiet (a-1-↑u) := by
  simp only [west,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases b : u<p
    · rw [Nat.mod_eq_of_lt b]
    rw [Nat.mod_eq_sub_mod (by omega : p≤u),ih _ (by omega),
      show a-1-↑u=a-1-↑(u-p)-↑p by omega,r _ (by omega)]

theorem periodicWest (a : Int) (p : Nat) (r : ∀i<a,quiet (i-↑p)=quiet i)
    (i : Int) (l : i<a) (m : Nat) : quiet (i-↑(p*m))=quiet i := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Int.natCast_add,←Int.sub_sub,r _ (by omega),ih]

theorem read (a : Int) (p : Nat) (h : 0<p) (l : a≤0)
    (r : ∀i<a,quiet (i-↑p)=quiet i) (v : Word) (d : Nat) (i : Int)
    (u : i<leftAt a p d v) :
    (west a p h).read (leftAt a p d v-i-1).toNat=join v d i := by
  have b := budget p (radius v d) h
  unfold leftAt start at u ⊢
  rw [western _ _ h r,join,if_pos (by omega),
    show a-1-↑(a-↑(span p (radius v d))-i-1).toNat=i+↑(span p (radius v d)) by omega]
  have w := periodicWest a p r (i+↑(span p (radius v d))) (by omega) (radius v d/p+1)
  rw [←span,Int.add_sub_cancel] at w
  exact w.symm

theorem installed (a : Int) (p : Nat) (h : 0<p) (l : a≤0)
    (r : ∀i<a,quiet (i-↑p)=quiet i) (v : Word) (d : Nat) :
    (encode a p h d).row (input v)=join v d := by
  funext i
  rw [Encoding.row]
  simp only [encode,decoded,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  have g : leftAt a p d v≤0 := by unfold leftAt start;omega
  split
  · exact read _ _ _ l r _ _ _ (by assumption)
  split
  · rw [show leftAt a p d v+↑(i-leftAt a p d v).toNat=i by omega]
  have b : i>1 := by omega
  rw [join,if_neg (by omega),(Chime.exterior v).2 i b]
  simp [Period.read]

theorem standard :
    ∃a p,∃h : 0<p,a≤0 ∧ ∀v d,(encode a p h d).row (input v)=join v d := by
  obtain ⟨a,p,h,r⟩ := (Chime.exterior []).1
  exact ⟨min a 0,p,h,by omega,installed _ _ _ (by omega) (fun i l => r i (by omega))⟩

theorem encoded (d : Nat) :
    ∃E : Encoding,∀w,
      E.row (input (deck w))=fixed w d ∧
      ((∃t,lost (E.row (input (deck w))) t) ↔ Halts CTS.next Chime.target.marked (entry w)) ∧
      ((∃t,reports (E.row (input (deck w))) t) ↔ Halts CTS.next Chime.target.marked (entry w)) := by
  obtain ⟨a,p,h,_,e⟩ := standard
  refine ⟨encode a p h d,fun w => ?_⟩
  rw [e]
  exact ⟨rfl,complete w d⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Peal
