import Rule30.PentaTollSwiftWakeRingTap

/-!
A physical one-tick gate followed by a sufficient condition for a
report at sites 0, −1, −8 and −9. The unmodified orbit supplies all
operands. Separate isolated changes at the control and at the next
output each flip the same channel at the same absolute arrival date.
The other channel can mask that change in the combined alarm.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 2000000

def Delivered (x : Row) (v : Nat) (q j : Int) :=
  ∃ k,q<k ∧ k≤j ∧ mismatch (run x v) k ∧
    ∃ a,v≤a ∧ a≤v+(-k).toNat ∧ alarm (run x a) 0

def Sensitive (x : Row) (t : Nat) (r : Int) :=
  let y := invert (run x t) (r-2)
  let z := invert (run x (t+1)) (r-1)
  let d := (-9-(r-1)).toNat
  let p := channels (run x (t+1+d)) 0
  run y 1 (r-1)=(!run x (t+1) (r-1)) ∧
  channels (run y (1+d)) 0=(p.1,!p.2) ∧ channels (run z d) 0=(p.1,!p.2)

def Issued (x : Row) (t : Nat) (site : Nat → Int) (q : Int) (n : Nat)
    (f : Nat → Bool) (p z : Bool) :=
  let l := site 0
  let r := site 1
  let out := (p ^^ f 0) ^^ f 1
  l<r ∧ r≤ -8 ∧ l-9≤q ∧ q<l-1 ∧ q%8=(r-1)%8 ∧
  (∀ k,k<n+2 → run x t (site k)=f k) ∧
  run x t (r-2)=(p ^^ f 0) ∧ run x t (r-1)=false ∧ run x t r=f 1 ∧
  run x (t+1) (r-1)=out ∧ run x (t+1) q=z ∧
  (out≠z → Delivered x (t+1) q (r-1)) ∧ Sensitive x t r

theorem delivered (x : Row) (v : Nat) {q j : Int} (l : q≤j) (r : j≤0)
    (z : q%8=j%8) (d : run x v j≠run x v q) : Delivered x v q j := by
  obtain ⟨k,a,c,g,u,w,b⟩ := strip l r z d
  exact ⟨k,a,c,g,v+u,by omega,by omega,by rw [run_add];exact b⟩

theorem sensitive (x : Row) (t : Nat) {r : Int} (l : r≤ -8) : Sensitive x t r := by
  have u := (single (run x t) (r-2)).1.after 1
  rw [←run_add,show r-2+↑(1:Nat)=r-1 by omega] at u
  refine ⟨(show ∀ a b : Bool,a≠b → a=(!b) by decide) _ _ u.1,?_,?_⟩
  · dsimp only
    rw [show 1+(-9-(r-1)).toNat=(0-9-(r-2)).toNat by omega,
      show t+1+(-9-(r-1)).toNat=t+(0-9-(r-2)).toNat by omega,run_add]
    exact changes _ (i:=0) (j:=r-2) (by omega)
  dsimp only
  rw [run_add x (t+1)]
  exact changes _ (i:=0) (j:=r-1) (by omega)

theorem issued (x : Row) (t : Nat) (site : Nat → Int) (q : Int) (n : Nat)
    (f : Nat → Bool) (p z : Bool)
    (a : site 0<site 1) (u : site 1≤ -8) (l : site 0-9≤q) (v : q<site 0-1)
    (w : q%8=(site 1-1)%8) (h : ∀ k,k<n+2 → run x t (site k)=f k)
    (g : run x t (site 1-2)=(p ^^ f 0)) (b : run x t (site 1-1)=false)
    (c : run x (t+1) q=z) : Issued x t site q n f p z := by
  have out : run x (t+1) (site 1-1)=((p ^^ f 0) ^^ f 1) := by
    rw [run,step,show site 1-1-1=site 1-2 by omega,show site 1-1+1=site 1 by omega,
      g,b,h 1 (by omega)]
    rfl
  refine ⟨a,u,l,v,w,h,g,b,h 1 (by omega),out,c,?_,sensitive x t u⟩
  intro d
  exact delivered x _ (by omega) (by omega) w (by rwa [out,c])

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
