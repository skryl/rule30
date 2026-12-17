import Rule30.PentaTollSwiftWakeLatch

/-!
Each enabled loop receives exactly one generated bit at site 7.
The west and the other seven cells of its packet are independent
of that bit. A separate one-site diagnostic reverses all subsequent
eligible matches. The ordinary run uses only the local updates.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Latch
open Rule30.Two.Feedback
open Switch (flip7)
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

variable {x : Row} {q b : Bool}

theorem restored (m : Nat) : Toll.supply program (2*m)=Toll.supply program 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,(cycle _).same,ih]

theorem again (h : Ready x q b) (m : Nat) :
    Ready (run x (time m)) (phase q m) b := by
  have a := even h m
  rw [Toll.Ready,restored] at a
  rw [Ready,initial]
  exact a

private theorem packed (q : Bool) (i : Fin 8) :
    (Five.packet (enter (!q) true)).testBit i.val=
      if i.val=7 then !(Five.packet (enter q true)).testBit i.val
      else (Five.packet (enter q true)).testBit i.val := by
  decide +revert +kernel

theorem literal (q : Bool) : row (!q) true=flip7 (row q true) := by
  funext i
  unfold flip7 row Toll.row
  by_cases l : i<0
  · rw [if_neg (by omega : i≠7),if_pos l,if_pos l]
  rw [if_neg l,if_neg l]
  by_cases e : i<8
  · rw [if_pos e,if_pos e,packed q ⟨i.toNat,by omega⟩]
    simp only
    simp only [show (i.toNat=7)=(i=7) by apply propext;omega]
  rw [if_neg e,if_neg e,if_neg (by omega)]

theorem alternate (h : Ready x q true) : Ready (flip7 x) (!q) true := by
  rw [Ready,initial] at h ⊢
  constructor
  · intro i l
    rw [flip7,if_neg (by omega)]
    exact h.base i l
  intro i l
  rw [flip7,packed q ⟨i,l⟩]
  simp only
  simp only [h.data i l,show (i=7)=((0:Int)+↑i=7) by apply propext;omega]

theorem clock (h : Ready x q true) (m : Nat) :
    Toll.plate.fires (run x (time m+11235)) ↔ phase q m=true := by
  rw [alarm h]
  constructor
  · rintro ⟨_,j,e,v⟩
    rw [show m=j by unfold time at e;omega]
    exact v
  exact fun g => ⟨rfl,m,rfl,g⟩

theorem reversed (h : Ready x q true) (k m : Nat) :
    let y := run x (time k)
    let t := time m+11235
    Toll.plate.fires (run (flip7 y) t) ↔ ¬Toll.plate.fires (run y t) := by
  have a := again h k
  dsimp only
  rw [clock (alternate a),clock a,phase,phase]
  exact (show ∀ v w : Bool,((!v) ^^ w)=true ↔ ¬(v ^^ w)=true by decide) _ _

theorem launch (h : Ready x q true) (m : Nat) :
    let y := run x (time m)
    y 5=true ∧ y 6=false ∧ y 7=phase q m ∧
    run y 1 6=(!phase q m) ∧ run y 2 5=phase q m :=
  Depth.westStep (even h m)

theorem loop (h : Ready x q true) (m : Nat) :
    let t := time m
    let c := run x t 7
    run x t 5=true ∧ run x t 6=false ∧ run x (t+1) 6=(!c) ∧
    run x (t+2) 5=c ∧ run x (t+69537) 5=run x (t+1) 6 ∧
    run x (t+139074) 7=run x (t+1) 6 ∧ run x (t+139074+1) 6=c ∧
    (Toll.plate.fires (run x (t+11235)) ↔ c=true) := by
  obtain ⟨p,g,v,s,e⟩ := launch h m
  obtain ⟨_,_,u,z,_⟩ := launch h (m+1)
  have r := (Switch.burstCells (c:=!phase q m) (b:=true) (odd h m)).1
  rw [toggle,show time (m+1)=time m+139074 by unfold time;omega] at u z
  dsimp only
  rw [run_add x (time m) 1,run_add x (time m) 2,run_add x (time m+139074) 1,
    s,e,v,u,z,Bool.not_not,clock h]
  exact ⟨p,g,rfl,rfl,r,rfl,rfl,Iff.rfl⟩

theorem immediate (h : Ready x q true) (m : Nat) :
    let y := run x (time m)
    let z := flip7 y
    run z 1 6=(!run y 1 6) ∧ run z 69537 5=(!run y 69537 5) ∧
    run z 139074 7=(!run y 139074 7) := by
  let y := run x (time m)
  have a := again h m
  have localEq (z : Row) (g : Ready z (z 7) true) :
      run z 1 6=(!z 7) ∧ run z 69537 5=(!z 7) ∧ run z 139074 7=(!z 7) := by
    have b := loop g 0
    have e : run z 1 6=(!z 7) := b.2.2.1
    exact ⟨e,b.2.2.2.2.1.trans e,b.2.2.2.2.2.1.trans e⟩
  have r : Ready y (y 7) true := by
    have v : y 7=phase q m := (launch h m).2.2.1
    rw [v];exact a
  have t : Ready (flip7 y) (flip7 y 7) true := by
    rw [show flip7 y 7=(!y 7) by simp [flip7]]
    exact alternate r
  obtain ⟨e,f,g⟩ := localEq y r
  obtain ⟨u,v,w⟩ := localEq (flip7 y) t
  dsimp only
  rw [u,v,w,e,f,g]
  simp [flip7]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Latch
