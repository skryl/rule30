import Rule30.QuickLibraryCarrier

/-!
The two detectors use a common timing pattern and the first seventeen
positive cells. After arrival a fixed alternating left tail rules out
another report. Before arrival a long run of ones is incompatible
with both periodic transport and the return of the terminal rail.
-/
namespace Rule30.Quick.Seven.Library.Carrier
open Decade (Rail packed)

set_option maxRecDepth 4000

def terminal (i : Nat) := if i≤360 then true else decide (i%2=1)

def flash (z : Row) := ∀ i : Int, -360≤i → i≤0 → z i=true

theorem dark {z : Row} (h : flash z) (t : Nat) (l : 0<t) (i : Int)
    (a : -360+↑t≤i) (b : i≤-↑t) : run z t i=false := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [run,step]
    by_cases k : t=0
    · subst t
      rw [run,h _ (by omega) (by omega),h i (by omega) (by omega)]
      rfl
    rw [ih (by omega) _ (by omega) (by omega),ih (by omega) i (by omega) (by omega),
      ih (by omega) (i+1) (by omega) (by omega)]
    rfl

def beacon (b : Bool) (j : Nat) :=
  if j≤360 then true else ((slot true b).get 0).testBit (j-361)

def marker (b : Bool) : Detector where
  start := -360
  pattern := List.ofFn fun i : Fin 378 => beacon b i.val
  nonempty := by intro h;have := congrArg List.length h;simp only [List.length_ofFn,List.length_nil] at this;omega

theorem signal (z : Row) (b : Bool) :
    (marker b).fires z ↔ ∀ j : Nat, j<378 → z (-360+↑j)=beacon b j := by
  simp only [Detector.fires,marker,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  exact ⟨fun h j l => h ⟨j,l⟩,fun h j => h _ j.isLt⟩

theorem shines {z : Row} {b : Bool} (h : (marker b).fires z) : flash z := by
  intro i l g
  let j := (i+360).toNat
  have a : j≤360 := by unfold j;omega
  have u := (signal z b).mp h j (by omega)
  rw [beacon,if_pos a,show -360+↑j=i by unfold j;omega] at u
  exact u

theorem lit {z : Row} {v : Bool} (h : ready z terminal v) : flash z := by
  obtain ⟨x,_,rfl⟩ := h
  intro i a b
  rw [packed,if_pos b,terminal,if_pos (by omega)]

private theorem border (x t : Nat) (i : Int) (l : i≤-361) :
    run (packed terminal x) t i=decide (i%2=1) := by
  induction t generalizing i with
  | zero =>
    rw [run,packed,if_pos (by omega),terminal,if_neg (by omega)]
    simp only [show (-i).toNat%2=1 ↔ i%2=1 by omega]
  | succ t ih =>
    rw [run,step,ih (i-1) (by omega),ih i l]
    by_cases h : i%2=1
    · simp [localRule,h,show (i-1)%2≠1 by omega]
    rw [ih (i+1) (by omega)]
    simp [localRule,h,show (i-1)%2=1 by omega,show (i+1)%2=1 by omega]

private theorem close (x t : Nat) :
    let u := run (packed terminal x) (3+t)
    u (-360)=false ∧ u (-359)=true := by
  induction t with
  | zero =>
    have a : ∀ j : Fin 4, run (packed terminal x) 1 (-360+↑j.val)=false := by
      intro j
      have u : packed terminal x (-360+↑j.val-1)=true := by
        by_cases l : j.val=0
        · rw [l];rfl
        rw [packed,if_pos (by omega),terminal,if_pos (by omega)]
      have v : packed terminal x (-360+↑j.val)=true := by
        rw [packed,if_pos (by omega),terminal,if_pos (by omega)]
      rw [run,run,step,u,v]
      rfl
    have f : run (packed terminal x) 1 (-360)=false := a ⟨0,by decide⟩
    have g : run (packed terminal x) 1 (-359)=false := a ⟨1,by decide⟩
    have h : run (packed terminal x) 1 (-358)=false := a ⟨2,by decide⟩
    have l : run (packed terminal x) 1 (-357)=false := a ⟨3,by decide⟩
    have u : run (packed terminal x) 2 (-360)=true := by
      change localRule (run (packed terminal x) 1 (-361)) (run (packed terminal x) 1 (-360)) (run (packed terminal x) 1 (-359))=true
      rw [border x 1 (-361) (by decide),f,g];rfl
    have v : run (packed terminal x) 2 (-359)=false := by
      change localRule (run (packed terminal x) 1 (-360)) (run (packed terminal x) 1 (-359)) (run (packed terminal x) 1 (-358))=false
      rw [f,g,h];rfl
    have w : run (packed terminal x) 2 (-358)=false := by
      change localRule (run (packed terminal x) 1 (-359)) (run (packed terminal x) 1 (-358)) (run (packed terminal x) 1 (-357))=false
      rw [g,h,l];rfl
    change localRule (run (packed terminal x) 2 (-361)) (run (packed terminal x) 2 (-360)) (run (packed terminal x) 2 (-359))=false ∧
      localRule (run (packed terminal x) 2 (-360)) (run (packed terminal x) 2 (-359)) (run (packed terminal x) 2 (-358))=true
    rw [border x 2 (-361) (by decide),u,v,w]
    exact ⟨rfl,rfl⟩
  | succ t ih =>
    let z := run (packed terminal x) (3+t)
    have e : z (-361)=true := border x _ _ (by decide)
    change localRule (z (-361)) (z (-360)) (z (-359))=false ∧
      localRule (z (-360)) (z (-359)) (z (-358))=true
    change z (-360)=false ∧ z (-359)=true at ih
    rw [e,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

private theorem late {z : Row} {v : Bool} (h : ready z terminal v) (t : Nat) (l : 0<t) :
    ¬flash (run z t) := by
  intro y
  by_cases a : t<3
  · have e := y (-180) (by decide) (by decide)
    rw [dark (lit h) t l _ (by omega) (by omega)] at e
    contradiction
  obtain ⟨x,_,rfl⟩ := h
  rw [show t=3+(t-3) by omega] at y
  have g := y (-360) (by decide) (by decide)
  rw [(close x (t-3)).1] at g
  contradiction

private theorem face {z : Row} {v : Bool} (h : ready z terminal v) (j : Nat) (l : j<378) :
    z (-360+↑j)=beacon v j := by
  rw [beacon]
  split
  · exact lit h _ (by omega) (by omega)
  next g =>
    obtain ⟨x,⟨i,e⟩,rfl⟩ := h
    have a : ∀ v : Bool, ∀ i : Fin (slot true v).count, ∀ k : Fin 17,
        ((slot true v).get i.val).testBit k.val=((slot true v).get 0).testBit k.val := by
      decide +kernel
    rw [show -360+(↑j:Int)=1+↑(j-361 : Nat) by omega,Decade.east]
    have p : Agree x ((slot true v).get i.val) (slot true v).width :=
      by rw [←e];exact Agree.truncate _ _
    exact (p _ (by rw [show (slot true v).width=27 by cases v <;> rfl];omega)).trans
      (a v i ⟨j-361,by omega⟩)

theorem detection {z : Row} {v : Bool} (h : ready z terminal v) (b : Bool) (t : Nat) :
    (marker b).fires (run z t) ↔ t=0 ∧ v=b := by
  constructor
  · intro a
    have u : t=0 := by
      apply Nat.eq_zero_of_not_pos
      intro k
      exact late h t (by omega) (shines a)
    subst t
    have g : z 17=beacon b 377 := (signal z b).mp a 377 (by decide)
    exact ⟨rfl,h.site.2.symm.trans (g.trans
      ((show ∀ b : Bool,beacon b 377=b by decide +kernel) _))⟩
  rintro ⟨rfl,rfl⟩
  exact (signal z _).mpr (face h)

end Rule30.Quick.Seven.Library.Carrier
