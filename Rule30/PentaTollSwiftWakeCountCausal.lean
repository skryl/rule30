import Rule30.PentaTollSwiftWakeCountResult

/-!
Any one of the intermediate XORs before the marked group can be
selected for the isolated comparison. Changing that one generated
bit shifts every later upper digit. It moves the first stationary
alarm by exactly ten ticks, with no change to the spatial markers.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2000000

def place (n t : Nat) : Int := ↑(offset n)+114-↑t

def Alone (x y : Nat → Row) (t : Nat) (j : Int) :=
  (∀ u,u<t → y u=x u) ∧ y t=invert (x t) j ∧ ∀ d,y (t+d)=run (y t) d

theorem prior (n s u : Nat) (b c : Bool) (l : u<s) :
    actual n b c (test s true) u=run (board n b c) u := by
  funext i
  rw [actual,untouched _ _ (test s true) l l,moving]

theorem alone (n s : Nat) (b c : Bool) (p : 0<s) :
    Alone (run (board n b c)) (actual n b c (test s true)) s (place n s) := by
  refine ⟨fun u l => prior _ _ _ _ _ l,?_,?_⟩
  · obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    funext i
    rw [Adder.comparison,prior _ _ _ _ _ (by omega),run]
    by_cases e : i=place n (v+1)
    · simp [place] at e
      simp [invert,place,e,test,Check.change]
    simp [place] at e
    simp [invert,place,e]
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    funext i
    rw [←Nat.add_assoc,Adder.comparison,ih,run]
    simp [test,Check.change,show s≠s+d+1 by omega]

theorem upper (n s t : Nat) (b c : Bool) (l : 610<s) (e : s≤t) :
    actual n b c (test s true) t (place n t)=(!run (board n b c) t (place n t)) := by
  rw [actual,moving,show place n t+↑t-↑(offset n)=114 by unfold place;omega,
    changed _ _ _ _ l e,Bool.xor_true]

theorem written (n m : Nat) (b c : Bool) :
    let t := beat m
    let j := place n (t+1)
    let x := run (board n b c)
    x t j=false ∧ x (t+1) j=(x t (j-1) ^^ x t (j+1)) ∧
      x (t+5) (place n (t+5))=(!x (t+1) j) := by
  obtain ⟨_,a,h,_,_,_,u,_,_,f,_⟩ := ordinary b c m
  have e : place n (beat m+1)+↑(beat m)-↑(offset n)=113 := by unfold place;omega
  dsimp only
  have v : run (board n b c) (beat m) (place n (beat m+1))=false := by
    rw [moving,e,a]
  refine ⟨v,?_,?_⟩
  · rw [run,step,v];rfl
  rw [moving,moving,show place n (beat m+5)+↑(beat m+5:Nat)-↑(offset n)=114 by unfold place;omega,
    show place n (beat m+1)+↑(beat m+1:Nat)-↑(offset n)=114 by unfold place;omega,
    f,u,h]

theorem generated (n m : Nat) (b c : Bool) (p : m<27+8*n) :
    let s := beat m+1
    let x := run (board n b c)
    let y := actual n b c (test s true)
    Alone x y s (place n s) ∧
    (∀ t,s≤t → y t (place n t)=(!x t (place n t))) ∧
    (∀ k,m<k → Step (path b c (test s true)) (beat k)) ∧
    Fires x (hit n (value b c)) ∧ Fires y (hit n (value b (!c))) ∧
    ¬signal (y (hit n (value b c))) ∧
    ((c=false ∧ hit n (value b (!c))=hit n (value b c)+10) ∨
      (c=true ∧ hit n (value b c)=hit n (value b (!c))+10)) := by
  have a : 610<beat m+1 := by unfold beat;omega
  have v : beat m+1+3<first n := by unfold first beat;omega
  exact ⟨alone _ _ _ _ (by omega),fun t e => upper _ _ _ _ _ a e,
    fun k l => turn _ _ _ _ _ a (by unfold beat;omega),alarm _ _ _,comparison n _ b c a v⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
