import Rule30.CompassBellApertureSevenQuayLive

namespace Rule30.Watched.Control.Seven.Edge.Quay
variable {driver : Driver}
open Well (scanner Config Journey)
open Harbor (block readAt detector observed probe)

def Flight (c : Track driver) (s : Row) (v : Spring.Controls) :=
  ∀ n j,j<15 →
    let y := readAt (block s v n) (v n) j
    y 0=c.pulse (15*n+j) ∧ (detector.fires y ↔ j=13 ∧ observed s v n=true)

variable {σ : Processor driver} {c : Track driver} {s : Row} {a : Config σ} {t : Nat} {v : Spring.Controls}

theorem Linked.quiet (h : Linked σ c t s a) (n : Nat)
    (p : ∀ j<n,run s j 0=c.pulse (t+j) ∧ (t+j)%15≠12) :
    ∃ b, Journey σ none a b ∧ Linked σ c (t+n) (run s n) b := by
  induction n with
  | zero => exact ⟨_,⟨0,.nil _⟩,h⟩
  | succ n ih =>
    obtain ⟨b,u,z⟩ := ih (fun i l => p i (by omega))
    obtain ⟨y,f,q⟩ := z.one (p n (by omega)).1 false
    rw [if_neg (p n (by omega)).2] at f
    rw [Bool.and_false,Spring.replace,if_neg (by decide)] at q
    exact ⟨_,f.pre u,q⟩

theorem Flight.cycle (g : Flight c s v) (n : Nat)
    (h : Linked σ c (15*n) (block s v n) a) :
    ∃ b, Well.Exposure σ (observed s v n) (v n) a b ∧
      Linked σ c (15*(n+1)) (block s v (n+1)) b := by
  let z := block s v n
  have f (j : Nat) (q : j≤13) : run z j 0=c.pulse (15*n+j) := by
    have u := (g n j (by omega)).1
    rw [readAt,if_neg (by omega)] at u
    exact u
  obtain ⟨b,⟨l,u⟩,d⟩ := h.quiet 12 (fun j q => ⟨f j (by omega),by omega⟩)
  obtain ⟨k,m,y⟩ := d.one (f 12 (by decide)) (v n)
  have p : (15*n+12)%15=12 := by omega
  rw [if_pos p] at m
  have w : Well.probe (phase (15*n+12))=true := by simp [phase,Well.probe,p];rfl
  rw [w,Bool.true_and] at y
  let r := Spring.replace (v n) (run z 13) 3
  have e (j : Nat) (q : j<2) : run r j 0=c.pulse (15*n+12+1+j) ∧
      (15*n+12+1+j)%15≠12 := by
    refine ⟨?_,by omega⟩
    have x := (g n (13+j) (by omega)).1
    rw [show 15*n+(13+j)=15*n+12+1+j by omega] at x
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rw [readAt,if_neg (by decide)] at x
      unfold r
      rw [run,Spring.replace]
      split
      · rw [flip,if_neg (by decide)];exact x
      exact x
    exact x
  obtain ⟨i,⟨_,r0⟩,r1⟩ := y.quiet 2 e
  change Well.Exposure σ (observed s v n) (v n) b k at m
  rw [show 15*n+12+1+2=15*(n+1) by omega] at r1
  exact ⟨_,(m.before u).after r0,r1⟩

def extent (x : Nat) := max 6 (x.log2+4)
def launch (c : Track driver) (x : Nat) :=
  let m := 0+c.width+1+extent x
  Well.board (m.log2+1) m (phase 0) (line c 0 (fun _ => false) 0 x)
def tape (σ : Processor driver) (c : Track driver) (x : Nat) := (scanner σ).encode (launch c x)
def initial (σ : Processor driver) (c : Track driver) (x : Nat) := CTS.initial (scanner σ).program (tape σ c x)

theorem start {x : Nat} (w : Placed s x) :
    Linked σ c 0 s (initial σ c x) := by
  have h : Well.Blank (extent x) x := fun i l => short x _ (by unfold extent at l;omega)
  refine ⟨x,w,(0+c.width+1+extent x).log2+1,0,extent x,fun _ => false,
    by omega,?_,?_,h,?_⟩
  · unfold extent;omega
  · exact Nat.le_of_lt Nat.lt_log2_self
  exact ((scanner σ).initial (launch c x)).symm

theorem generated {d : Spring.Controls} {b : Bool} {i x : Nat}
    (h : Well.Fires σ b (Well.play σ d (initial σ c x) i)) : (tape σ c x).length≤i := by
  rw [initial,tape,←Tag.Table.initial] at h
  exact Well.produced (Well.unused _ _ _ _ _) h

end Rule30.Watched.Control.Seven.Edge.Quay
