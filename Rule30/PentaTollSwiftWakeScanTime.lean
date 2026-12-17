import Rule30.PentaTollSwiftWakeScanChange

/-!
The first nonempty two-tick group encodes the position of the
changed slot. Its start date identifies a neighboring pair of slots.
Two highs mean the even slot, and exactly one high means the odd
slot. The rule works for arbitrary disturbances farther west.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
set_option Elab.async false
set_option maxHeartbeats 2200000

def shift (k : Nat) := 2*((k+1)/2-radius (first k))
def date (k : Nat) := start (first k)+shift k

variable {y : Row} {k s t : Nat}

theorem arithmetic (k : Nat) :
    shift k+1<duration (first k) ∧ (shift k)%2=0 ∧
      shift k+2*radius (first k)=k+k%2 := by
  unfold shift duration radius first
  omega

theorem dates (k : Nat) :
    watch (date k)=site (first k) ∧ watch (date k+1)=site (first k)+1 ∧
    (↑(date k):Int)-↑k=site (first k)+↑(k%2:Nat) := by
  obtain ⟨a,b,c⟩ := arithmetic k
  have p : 3≤first k := by unfold first;omega
  rw [date,Nat.add_assoc,alternating p (show shift k<duration (first k) by omega),
    alternating p a,b,show (shift k+1)%2=1 by omega]
  unfold site
  omega

theorem unique {k i : Nat} (e : date k=date i) (b : k%2=i%2) : k=i := by
  have log (n : Nat) : (date n).log2=first n :=
    epoch (by unfold first;omega) (by have := arithmetic n;omega)
  have u : first k=first i := by rw [←log,e,log]
  have a := (arithmetic k).2.2
  rw [u] at a
  rw [date,date,u] at e
  have z := (arithmetic i).2.2
  omega

theorem ahead (l : t<date k) : (↑t:Int)-↑k<watch t := by
  by_cases h : t<start (first k)
  · exact outside k t h
  have b := arithmetic k
  have p : 3≤first k := by unfold first;omega
  unfold date at l
  have u := alternating p (show t-start (first k)<duration (first k) by omega)
  rw [Nat.add_sub_of_le (by omega)] at u
  rw [u,site]
  omega

theorem prior (v : Rightmost y (run (row []) s) (↑s-↑k))
    (l : s≤t) (a : t<date k) : ¬heard y s t := by
  intro g
  rw [heard,(location v l).2 _ (ahead a)] at g
  exact dark _ g

theorem old (k : Nat) :
    let i := site (first k)
    run (row []) (date k) i=false ∧ run (row []) (date k) (i+1)=false ∧
      run (row []) (date k) (i+2)=false := by
  have low (t : Nat) : run (row []) t (watch t)=false :=
    (show ∀ b : Bool,¬b=true → b=false by decide) _ (dark t)
  have a := low (date k)
  have b := low (date k+1)
  rw [(dates k).1] at a
  rw [(dates k).2.1,run_add,sent,a] at b
  simp at b
  exact ⟨a,b⟩

theorem pulse (v : Rightmost y (run (row []) s) (↑s-↑k)) (l : s≤date k) :
    if k%2=0 then heard y s (date k) ∧ heard y s (date k+1)
    else (heard y s (date k) ↔ ¬heard y s (date k+1)) := by
  obtain ⟨a,b,c⟩ := dates k
  obtain ⟨q,r,z⟩ := old k
  have d := location v l
  rw [c] at d
  unfold heard
  rw [a,b,show date k+1-s=date k-s+1 by omega,run_add,sent]
  split
  next p =>
    rw [p,Int.natCast_zero,Int.add_zero] at d
    have h := d.1
    rw [q] at h
    rw [d.2 (site (first k)+1) (by omega),d.2 (site (first k)+2) (by omega),r,z]
    simp [show run y (date k-s) (site (first k))=true from
      (show ∀ a : Bool,a≠false → a=true by decide) _ h]
  next p =>
    rw [show k%2=1 by omega,Int.natCast_one] at d
    have h := d.1
    rw [r] at h
    rw [show run y (date k-s) (site (first k)+1)=true from
      (show ∀ a : Bool,a≠false → a=true by decide) _ h]
    simp

theorem firstHit (v : Rightmost y (run (row []) s) (↑s-↑k))
    (l : s≤date k) (p : k%2=0) :
    heard y s (date k) ∧ ∀ t,s≤t → t<date k → ¬heard y s t := by
  have g := pulse v l
  rw [if_pos p] at g
  exact ⟨g.1,fun _ b a => prior v b a⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
