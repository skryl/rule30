import Rule30.CompassBellCrestSelectorCheck

namespace Rule30.HiddenTile.Selector
open Ruler (frame)

def Contact (x : Row) (j : Int) (a b s : Bool) :=
  Strip x j 30 (word a b s) ∧ Pace.seam.On x (j+30)

def change (x : Row) (j : Int) (r : Probe) : Row := fun i =>
  if j≤i ∧ i<j+30 then x i ^^ (mask r).testBit (i-j).toNat else x i

def toggle (x : Row) (j : Int) : Row := fun i => if i=j then !(x i) else x i

variable {x : Row} {j : Int} {a b s : Bool}

theorem unchanged (x : Row) (j : Int) : change x j .ordinary=x := by
  funext i
  simp [change,mask]

theorem one (x : Row) (j : Int) {r : Probe} {k : Nat} (l : k<30) (f : mask r=2^k) :
    change x j r=toggle x (j+↑k) := by
  funext i
  rw [change,toggle,f,Nat.testBit_two_pow]
  by_cases u : i=j+↑k
  · rw [if_pos (by omega),if_pos u,decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg u]
  split
  · rw [decide_eq_false (by omega),Bool.xor_false]
  rfl

theorem Contact.read (h : Contact x j a b s) :
    x (j+3)=s ∧ x (j+8)=a ∧ x (j+20)=b := by
  obtain ⟨f,g,p⟩ := readers a b s
  exact ⟨(h.1 3 (by decide)).trans f,(h.1 8 (by decide)).trans g,
    (h.1 20 (by decide)).trans p⟩

theorem Contact.tested (h : Contact x j a b s) (r : Probe) :
    frame (change x j r) 31 j=out a b s r := by
  obtain ⟨u,i,l,p⟩ := h
  have f : Strip (change x j r) (j+30-↑(30:Nat)) 30 (test a b s r) := by
    intro k hk
    rw [show j+30-↑(30:Nat)+↑k=j+↑k by omega,change,if_pos (by omega),u k hk,
      show (j+↑k-j).toNat=k by omega,test,Nat.testBit_xor]
  have t : Strip (change x j r) (j+30) (Pace.seam.width i) (Pace.seam.value i) := by
    intro k hk
    rw [change,if_neg (by omega)]
    exact p _ hk
  obtain ⟨y,g⟩ := possible ⟨i,l⟩
  have z := Pace.join f (t.trim y rfl) (small a b s r)
  rw [show j+30-↑(30:Nat)=j by omega] at z
  exact sound z (List.all_eq_true.mp (checked r a b s) _ g)

theorem Contact.answer (h : Contact x j a b s) : run x 31 (j+31)=action a b s := by
  have g := h.tested .ordinary
  rw [unchanged] at g
  exact g

theorem Contact.select (h : Contact x j a b s) :
    run (toggle x (j+3)) 31 (j+31)=action a b (!s) := by
  have g := h.tested .select
  rw [one _ _ (k:=3) (by decide) rfl] at g
  exact g

theorem Contact.first (h : Contact x j a b s) :
    run (toggle x (j+8)) 31 (j+31)=action (!a) b s := by
  have g := h.tested .first
  rw [one _ _ (k:=8) (by decide) rfl] at g
  exact g

theorem Contact.second (h : Contact x j a b s) :
    run (toggle x (j+20)) 31 (j+31)=action a (!b) s := by
  have g := h.tested .second
  rw [one _ _ (k:=20) (by decide) rfl] at g
  exact g

end Rule30.HiddenTile.Selector
