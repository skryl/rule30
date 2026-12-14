import Rule30.WatchFifteenSpeed

/-!
A single changed control cell at any return to phase 7 changes both
the next marker and the number of blocks left after 72 ticks.
With one block left it changes the first report from tick 81 to 70.
-/
namespace Rule30.Watched.Control.Fifteen

open Store

private theorem same (n x y : Nat) : Match (pack n x) (pack n y) (15*n) := by
  intro i hi
  have a (z : Nat) : (pack n z).testBit i=(16332:Nat).testBit (i%15) := by
    have k : Match (pack n z >>> (15*(i/15))) 16332 15 :=
      Match.same (count n z (by omega))
    have e := k (i%15) (by omega)
    rw [Nat.testBit_shiftRight,show 15*(i/15)+i%15=i by omega] at e
    exact e
  exact (a x).trans (a y).symm

theorem toggle (p : Rail) (d x j : Nat) :
    Watched.flip (build p (pack d x)) (site d j)=build p (pack d (x ^^^ 2^j)) := by
  have val (y k : Nat) : build p (pack d y) (1+↑(15*d+k))=y.testBit k := by
    rw [Control.right,←Nat.testBit_shiftRight,extract]
  funext i
  rw [Watched.flip,site]
  by_cases h : i≤0
  · obtain ⟨u,rfl⟩ : ∃ u : Nat,i= -↑u := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),Control.left,Control.left]
  obtain ⟨u,rfl⟩ : ∃ u : Nat,i=1+↑u := ⟨(i-1).toNat,by omega⟩
  by_cases l : u<15*d
  · rw [if_neg (by omega),Control.right,Control.right]
    exact same _ _ _ u l
  obtain ⟨k,rfl⟩ : ∃ k,u=15*d+k := ⟨u-15*d,by omega⟩
  rw [val,val,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases a : k=j
  · rw [if_pos (by omega)];simp [a]
  rw [if_neg (by omega)]
  simp [a,Ne.symm a]

def alternate (x : Nat) := x ^^^ 2^13
def other (x : Nat) := go 7 (block (alternate x))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private theorem trajectories :
    Short.check 6 15 (· != 16332) (bits 8) ⟨23+15,[block 0x137898]⟩=true ∧
    Short.check 5 15 (· == 0x7898) (bits 7) ⟨23+15,[block 0x135898]⟩=true := by
  decide +kernel

variable {x : Nat}

theorem Word.swap (h : Word 7 x) :
    safe 7 (block (alternate x))=true ∧ other x%2^15=0x7898 := by
  have b : alternate x%2^23=0x135898 := (changed h.front 13).trans rfl
  obtain ⟨a,d⟩ := Short.load b trajectories.2
  exact ⟨a,beq_iff_eq.mp d⟩

set_option maxRecDepth 5000 in
theorem Word.earlier (h : Word 7 x) :
    First (seed 1 x) 81 ∧ First (Watched.flip (seed 1 x) (site 1 13)) 70 := by
  rw [seed,state,toggle]
  refine ⟨h.report 1,?_⟩
  have a := follow h.swap.1
  have b : fire 7 (other x)=true := by
    rw [fire_match ((Match.same (n:=15) h.swap.2).restrict (by decide)) (by decide)]
    decide
  exact a.completes (exit b)

private theorem shortened (h : Word 7 x) :
    safe 1 (block (other x))=true ∧ go 1 (block (other x))%32768≠16332 := by
  have b : Match (block (other x)) (block 0x7898) (15+(bits 1).length) :=
    (Match.same (Cover.match_start true h.swap.2)).restrict (by decide)
  obtain ⟨a,d⟩ := transfer _ b
  rw [safe,a,go,show 32768=2^15 by decide,d.clip]
  decide +kernel

theorem Word.fewer (h : Word 7 x) (k : Nat) :
    let s := seed (k+2) x
    let t := Watched.flip s (site (k+2) 13)
    delay s (k+2)=81 ∧ delay t (k+2)=63 ∧
    digit (run s 81) (k+1)=true ∧ digit (run t 63) (k+1)=false ∧
    Depth (run s 72) (k+1) ∧ Depth (run t 72) k := by
  dsimp only
  have e : Watched.flip (seed (k+2) x) (site (k+2) 13)=seed (k+2) (alternate x) :=
    toggle _ _ _ _
  rw [e]
  have a : delay (seed (k+2) (alternate x)) (k+2)=63 := by
    have j : alternate x%2^23=0x135898 := (changed h.front 13).trans rfl
    have p := Match.same j
    rw [delay,change,digit,read,read,read,p 13 (by decide),p 18 (by decide),p 0 (by decide)]
    rfl
  have b := shifted h.step.1 (k+1)
  have c := shifted h.swap.1 (k+1)
  have d : Gap (seed (k+2) x) 81 (seed (k+1) (move 7 x)) := by
    have z := follow b.1
    rw [b.2] at z
    exact z
  have f : Gap (seed (k+2) (alternate x)) 63 (seed (k+1) (other x)) := by
    have z := follow c.1
    rw [c.2] at z
    exact z
  rw [a,d.eq,f.eq,(h.step.2.signals _).1,digit,read,
    Match.same (n:=15) h.swap.2 0 (by decide)]
  refine ⟨(h.signals _).2.2.1,rfl,rfl,rfl,?_,?_⟩
  · obtain ⟨p,q⟩ := Short.load h.front trajectories.1
    obtain ⟨l,m⟩ := shifted p (k+1)
    have z := (follow l).eq
    rw [m] at z
    change run (seed (k+2) x) 72=_ at z
    rw [z]
    exact ⟨_,bne_iff_ne.mp q,Control.right _ _⟩
  obtain ⟨p,q⟩ := shortened h
  obtain ⟨l,m⟩ := shifted p k
  have z := (follow l).eq
  rw [m] at z
  change run (seed (k+1) (other x)) 9=_ at z
  rw [show 72=63+9 by decide,run_add,f.eq,z]
  exact ⟨_,q,Control.right _ _⟩

theorem repeated (h : Word 7 x) (n k : Nat) :
    let s := seed (k+2+11*n) x
    let v := run s (693*n)
    let w := Watched.flip v (site (k+2) 13)
    delay v (k+2)=81 ∧ delay w (k+2)=63 ∧
    digit (run v 81) (k+1)=true ∧ digit (run w 63) (k+1)=false ∧
    Depth (run v 72) (k+1) ∧ Depth (run w 72) k := by
  obtain ⟨a,b⟩ := h.recurs n (k+2)
  dsimp only
  rw [a.eq]
  exact b.fewer k

end Rule30.Watched.Control.Fifteen
