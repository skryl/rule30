import Rule30.PentaKeelKey

/-! Each appendant position costs one later sample on the service ray,
and no masks are queried when there is no append. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

variable (p : CTS.Program) (w : Word)
local notation "X" => board w

theorem pop {i k : Nat} {d : Bool} {v : Word}
    (h : state p X i=issued w k (d::v)) :
    state p X (i+1)=issued w (k+1) v (Veil.issue p k d).length := by
  rw [next p X h rfl,current w p h]
  rfl

theorem write {i k n : Nat} {v : Word}
    (h : state p X i=issued w k v (n+1)) :
    state p X (i+1)=issued w k (v++[appendBit p k (n+1)]) n := by
  have e : done (issued w k v (n+1))=false := by simp [done,issued,service]
  rw [next p X h e,fresh w p h]
  rw [issued,issued,append]
  rfl

theorem output (k : Nat) (d : Bool) (a : Nat) (l : a<(Veil.issue p k d).length) :
    appendBit p (k+1) ((Veil.issue p k d).length-a)=(Veil.issue p k d)[a] := by
  cases d with
  | false => simp [Veil.issue] at l
  | true =>
    rw [appendBit,Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt l),
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem l]
    rfl

theorem issuedAt {i k : Nat} {d : Bool} {v : Word}
    (h : state p X i=issued w k (d::v))
    (a : Nat) (l : a≤(Veil.issue p k d).length) :
    let out := Veil.issue p k d
    state p X (i+1+a)=issued w (k+1) (v++out.take a) (out.length-a) := by
  let out := Veil.issue p k d
  change state p X (i+1+a)=issued w (k+1) (v++out.take a) (out.length-a)
  change a≤out.length at l
  induction a with
  | zero => rw [List.take_zero,List.append_nil];exact pop p w h
  | succ a ih =>
    have u := ih (by omega)
    have b : out.length-a=out.length-(a+1)+1 := by omega
    rw [b] at u
    have m := write p w u
    rw [←b,output p k d a l,List.append_assoc] at m
    rw [List.take_succ_eq_append_getElem (show a<out.length by omega)]
    exact m

theorem transition {i k : Nat} {d : Bool} {v : Word}
    (h : state p X i=issued w k (d::v)) :
    let out := Veil.issue p k d
    state p X (i+1+out.length)=issued w (k+1) (v++out) := by
  have z := issuedAt p w h _ (Nat.le_refl _)
  dsimp only at z
  rw [Nat.sub_self,List.take_length] at z
  exact z

def visit (k : Nat) := ready w.length+2*k+(line p w k).length-w.length

theorem growth (k : Nat) (h : line p w k≠[]) :
    w.length≤k+(line p w k).length := by
  induction k with
  | zero => simp [show line p w 0=w from rfl]
  | succ k ih =>
    have x := Veil.earlier_live p w _ h k (by omega)
    have y := ih x
    obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil x
    rw [e,List.length_cons] at y
    rw [Veil.update _ _ _ _ _ e,List.length_append]
    omega

theorem startAt (k : Nat) (h : ∀i<k, line p w i≠[]) :
    state p X (visit p w k)=issued w k (line p w k) := by
  induction k with
  | zero =>
    rw [visit,show line p w 0=w from rfl,Nat.mul_zero,Nat.add_zero,Nat.add_sub_cancel]
    exact beginAt w p
  | succ k ih =>
    have l := h k (by omega)
    have c := ih (fun i v => h i (by omega))
    have g := growth p w k l
    obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil l
    rw [e] at c
    rw [e,List.length_cons] at g
    have u := Veil.update p w k d v e
    have j : visit p w (k+1)=visit p w k+1+(Veil.issue p k d).length := by
      rw [visit,visit,u,e,List.length_append,List.length_cons];omega
    rw [j,u]
    exact transition p w c

end Rule30.Penta.Keel
