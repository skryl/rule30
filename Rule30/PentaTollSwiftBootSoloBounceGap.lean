import Rule30.PentaTollSwiftBootSoloBounceCycle

/-! A single high-pulse train on site 3, gated by the fixed clock.
Consecutive highs with separation 69535 give exactly the reversal
reports. The argument does not assume that any pickup is correct. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def chime (x : Row) (t : Nat) := run x t 3=true ∧
  ∃a,Sync.Signal x a ∧ (t=a+1 ∨ t=a+3)
def interval (x : Row) (t d : Nat) := chime x t ∧ chime x (t+d) ∧
  ∀i,t<i → i<t+d → ¬chime x i
def close (x : Row) (t : Nat) := interval x t 69535

variable {x : Row}

theorem train (h : Sync.Timed x) (t : Nat) :
    chime x t ↔ run x t 3=true ∧ ∃k,t=69537*k+1 ∨ t=69537*k+3 := by
  constructor
  · rintro ⟨r,a,f,v⟩
    obtain ⟨k,rfl⟩ := (h.aligned _).mp f
    exact ⟨r,k,v⟩
  rintro ⟨r,k,v⟩
  exact ⟨r,_,h.marked k,v⟩

theorem measured (h : Sync.Timed x) (t : Nat) :
    close x t ↔ ∃j,t=69537*j+3 ∧ run x (69537*j+3) 3=true ∧
      run x (69537*(j+1)+1) 3=true := by
  constructor
  · rintro ⟨r,s,_⟩
    obtain ⟨a,j,m⟩ := (train h _).mp r
    obtain ⟨b,k,n⟩ := (train h _).mp s
    have g : t=69537*j+3 := by omega
    have z : t+69535=69537*(j+1)+1 := by omega
    rw [g] at a
    rw [z] at b
    exact ⟨j,g,a,b⟩
  rintro ⟨j,rfl,a,b⟩
  refine ⟨(train h _).mpr ⟨a,j,Or.inr rfl⟩,?_,?_⟩
  · rw [show 69537*j+3+69535=69537*(j+1)+1 by omega]
    exact (train h _).mpr ⟨b,j+1,Or.inl rfl⟩
  intro i l u v
  obtain ⟨_,k,g⟩ := (train h _).mp v
  omega

theorem since (b : Bool) (w : List Bool) (u : Nat) :
    let x := (station true).raw b w
    close (run x 344) u ↔ ∃j,u=69537*j+3 ∧ alarm (observe true x) j=true := by
  have h : Sync.Timed (run ((station true).raw b w) 344) := by
    rw [(station true).installed]
    exact Sync.timed _ _ _
  dsimp only
  rw [measured h]
  simp only [lamps,←run_add,show ∀j,344+(69537*j+3)=69537*j+347 by intro j;omega,
    show ∀j,344+(69537*(j+1)+1)=69537*(j+1)+345 by intro j;omega]

theorem detector (b : Bool) (w : List Bool) (t : Nat) :
    let x := (station true).raw b w
    reportAt true (run x t) ↔ close (run x 344) (t+3) := by
  have r := since b w (t+3)
  have q := report_iff true b w t
  dsimp only at r q ⊢
  rw [r,q]
  simp only [Nat.add_right_cancel_iff]

theorem initialGaps {w : List Bool} (v : Shared w) (b : Bool) :
    let z := run (Bounce.board w b) 344
    (close z 3 ↔ b=true) ∧
      let u := if b then 486762 else 347688
      close z u ∧ ∀i,3<i → i<u → ¬close z i := by
  obtain ⟨first,r,s⟩ := v.report b
  dsimp only
  rw [show (if b then 486762 else 347688)=(if b then 486759 else 347685)+3 by cases b <;> rfl]
  refine ⟨(detector b w 0).symm.trans first,(detector b w _).mp r,?_⟩
  intro i l u g
  have a := (detector b w (i-3)).mpr
  rw [show i-3+3=i by omega] at a
  exact s (i-3) (by omega) (by omega) (a g)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
