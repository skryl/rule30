import Rule30.TrackNeedleCopy

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

variable {p q : Nat → Int} {n b s t a c : Nat}

theorem Settle.after {v : Word} {e : Bool} (z : Settle p a c v n e) : c≤n := by
  unfold Settle at z
  split at z <;> omega

theorem Settle.replace {v : Word} {e : Bool} (z : Settle p a c v n e) (l : a<c)
    (h : Same p q n) : Settle q a c v n e := by
  have d := z.after
  unfold Settle at *
  split at z <;> rename_i f
  · rw [if_pos f]
    have x : choice p a c=choice q a c := by rw [choice,choice,head,head,h _ d,h _ (by omega : a≤n)]
    have r : choice q a c≤n := by unfold choice;split <;> omega
    rw [x,sameRecord h r] at z
    exact z
  rw [if_neg f]
  exact ⟨z.1,z.2.1.replace h,z.2.2⟩

variable {P : CTS.Program} {r u : State P}

theorem Move.replace (g : Move p s r t u) (h : Same p q t) : Move q s r t u := by
  obtain ⟨x,y,a,c,v,z,f⟩ := g
  have l := v.order.2
  have e := f.after
  have b := h _ (show a≤t by omega)
  have d := h c e
  have j := f.replace l h
  rw [update,head,b,d] at j
  rw [later,b,d] at z
  exact ⟨x,y,a,c,v.replace (h.cut e),z,j⟩

theorem Report.replace (a : Report p s r n) (h : Same p q n) : Report q s r n := by
  induction a with
  | now e => exact .now e
  | next m f ih => exact .next (m.replace (h.cut f.later)) (ih h)

def Fires (P : CTS.Program) (x : Row) (n : Nat) :=
  ∃p,(∀s,s≤n → Edge (Ruler.frame x s) (p s)) ∧ Report p 0 (Init P p) n

theorem localTest {x : Row} (g : Stream x p) :
    Fires P x n ↔ Report p 0 (Init P p) n := by
  constructor
  · rintro ⟨q,e,y⟩
    have a : Same q p n := fun _ l => unique (e _ l) (g _)
    have b := y.replace a
    rw [show Init P q=Init P p by unfold Init;rw [a 0 (Nat.zero_le _)]] at b
    exact b
  exact fun z => ⟨p,fun _ _ => g _,z⟩

theorem accepts {u : Word} (h : u≠[]) (P : CTS.Program) :
    (∃n,Fires P (encode u) n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) := by
  constructor
  · rintro ⟨n,r⟩
    exact sound h ((localTest (installed u)).mp r) (initial h P)
  intro l
  obtain ⟨n,a⟩ := complete h (initial h P) l
  exact ⟨n,(localTest (installed u)).mpr a⟩

end Rule30.TrackNeedle
