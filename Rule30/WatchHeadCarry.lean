import Rule30.WatchHeadReturn

/-!
The nested visits implement the carries of an ordinary binary increment.
Encode n by launch n+1. At each visited address the old logical digit is
the complement of the local raw bit. The crossing writes the complement
of the new digit there. It is read back literally at the next visit.
For digits not visited, the statement is about their logical value,
not equality of their raw cells from tick to tick.
-/
namespace Rule30.HeadContact
open Ruler (frame add origin)

def digit (n i : Nat) := decide (2^i≤n%2^(i+1))

private theorem block (i m : Nat) (a : Nat) (h : a<2^i) :
    (a+2^i*m)%2^i=a ∧ (a+2^i*m)/2^i=m := by
  have p := Nat.two_pow_pos i
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt h,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem split {n i m : Nat} (a : n+1=2^i*(2*m+1)) :
    n%2^(i+1)=2^i-1 ∧ (n+1)%2^(i+1)=2^i ∧
    n/2^(i+1)=m ∧ (n+1)/2^(i+1)=m := by
  have p := Nat.two_pow_pos i
  rw [Nat.mul_succ,←Nat.mul_assoc,←Nat.pow_succ,Nat.succ_eq_add_one] at a
  have lt : 2^i<2^(i+1) := by rw [Nat.pow_succ];omega
  have b := block (i+1) m (2^i-1) (by omega)
  have c := block (i+1) m (2^i) lt
  rw [show 2^i-1+2^(i+1)*m=n by omega] at b
  rw [show 2^i+2^(i+1)*m=n+1 by omega] at c
  exact ⟨b.1,c.1,b.2,c.2⟩

private theorem access_bits {n i m : Nat} (a : n+1=2^i*m) :
    digit (n+1) i=decide (m%2=1) ∧ digit n i=(!decide (m%2=1)) := by
  unfold digit
  by_cases u : m%2=1
  · have g := split (n:=n) (i:=i) (m:=m/2) (by rw [a,show 2*(m/2)+1=m by omega])
    rw [g.1,g.2.1,decide_eq_true u]
    have := Nat.two_pow_pos i
    simp [show 2^i-1<2^i by omega]
  have h : 0<m := by
    by_cases z : m=0
    · simp [z] at a
    omega
  have e : n+1=2^(i+1)*(m/2) := by
    rw [a,Nat.pow_succ,Nat.mul_assoc,show 2*(m/2)=m by omega]
  have z : (n+1)%2^(i+1)=0 := Nat.mod_eq_zero_of_dvd ⟨_,e⟩
  have p := Nat.two_pow_pos i
  have q : 2^i<2^(i+1) := by rw [Nat.pow_succ];omega
  have b := block (i+1) (m/2-1) (2^(i+1)-1) (by omega)
  have t : 2^(i+1)*(m/2-1)+2^(i+1)=n+1 := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show m/2-1+1=m/2 by omega,←e]
  rw [show 2^(i+1)-1+2^(i+1)*(m/2-1)=n by omega] at b
  rw [z,b.1,decide_eq_false u]
  simp [Nat.ne_of_gt p,show 2^i≤2^(i+1)-1 by omega]

namespace Train
variable (e : Train)

/-- Exactly one visit every 2^i launches, including launch 0. -/
theorem scheduled (n i : Nat) :
    Reaches (e.phase n) e.site (e.distance i) ↔ 2^i ∣ n := by
  constructor
  · intro h
    by_cases zero : n=0
    · simp [zero]
    obtain ⟨j,m,rfl⟩ := Ruler.decompose n (by omega)
    have low : i≤j := by
      by_cases a : j<i
      · have b := (e.bounds j).1
        have c := h _ (by omega) (e.increasing a)
        rw [(e.stop j m).2] at c
        contradiction
      omega
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 low) (Nat.dvd_mul_right _ _)
  rintro ⟨m,rfl⟩
  exact e.reaches i m

theorem phase_add (n m : Nat) :
    e.phase (n+m)=frame (e.phase n) (e.period*m) := by
  rw [phase,phase,Nat.mul_add,add]

/-- The crossing output is reused at the next visit, with no intervening
visit to this address. There may be many shorter scans in between. -/
theorem reuse {n i : Nat} (a : Reaches (e.phase n) e.site (e.distance i)) :
    Reaches (e.phase (n+2^i)) e.site (e.distance i) ∧
    probe (e.phase (n+2^i)) e.site (e.distance i)=write (e.phase n) e.site (e.distance i) ∧
    ∀ k, 0<k → k<2^i → ¬Reaches (e.phase (n+k)) e.site (e.distance i) := by
  have dv := (e.scheduled n i).1 a
  obtain ⟨m,rfl⟩ := dv
  have b := (e.armed i m).cycle
  rw [e.phase_add _ (2^i)]
  refine ⟨b.1.reaches,b.2.1,?_⟩
  intro k pos low h
  have g := (e.scheduled _ _).1 h
  have d := (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).2 g
  have := Nat.le_of_dvd pos d
  omega

/-- The row for input n is an actual phase of a single orbit. -/
def install (n : Nat) := e.phase (n+1)

def valueAt (x : Row) (w : Nat) := (e.count x w + (2^w-1))%2^w

theorem installed (n w : Nat) : e.valueAt (e.install n) w=n%2^w := by
  have := Nat.two_pow_pos w
  rw [valueAt,install,e.decode,Nat.mod_add_mod,
    show n+1+(2^w-1)=n+2^w by omega,Nat.add_mod_right]

theorem increment (n : Nat) : frame (e.install n) e.period=e.install (n+1) := by
  rw [install,install,e.phase_add (n+1),Nat.mul_one]

theorem forever (n m : Nat) :
    frame (e.install n) (e.period*m)=e.install (n+m) := by
  rw [install,install,←e.phase_add,show n+1+m=n+m+1 by omega]

/-- Each visit sees the old digit and writes the new digit, in
active-low polarity. Equalities refer to literal Rule 30 cells. -/
theorem visit {n i : Nat} (a : Reaches (e.install n) e.site (e.distance i)) :
    e.install n (e.ray i)=(!digit n i) ∧
    probe (e.install n) e.site (e.distance i)=(!digit n i) ∧
    write (e.install n) e.site (e.distance i)=(!digit (n+1) i) := by
  obtain ⟨m,d⟩ := (e.scheduled (n+1) i).1 a
  obtain ⟨u,v⟩ := access_bits d
  rw [install,d,e.value,e.read,(e.armed i m).cycle.2.2,e.read]
  rw [←d,u,v]
  simp

/-- The first zero in the old logical count stops the scan. The
entire higher part of the count survives, without a size bound. -/
theorem ripple (n : Nat) :
    ∃ i, Stops (e.install n) e.site (e.distance i) ∧
      (∀ j, Reaches (e.install n) e.site (e.distance j) ↔ j≤i) ∧
      n%2^(i+1)=2^i-1 ∧ (n+1)%2^(i+1)=2^i ∧
      n/2^(i+1)=(n+1)/2^(i+1) := by
  obtain ⟨i,m,h⟩ := Ruler.decompose (n+1) (by omega)
  obtain ⟨a,b,c,d⟩ := split h
  have stop : Stops (e.install n) e.site (e.distance i) := by
    rw [install,h];exact e.stop i m
  refine ⟨i,stop,?_,a,b,c.trans d.symm⟩
  intro j
  constructor
  · intro r
    by_cases f : i<j
    · have l := (e.bounds i).1
      have g := r _ (by omega) (e.increasing f)
      rw [stop.2] at g
      contradiction
    omega
  intro low
  rw [install,e.scheduled,h]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 low) (Nat.dvd_mul_right _ _)

end Train

/-- The minimal example starts with one isolated high cell. -/
def single : Train where
  seed := Counter.one
  site := 0
  period := 1
  active := by decide
  start := Center.single
  ready := by
    intro i hi
    simp [frame,run,step,localRule,Counter.one,show i+1≠0 by omega,show i+1+1≠0 by omega]

theorem single.finite (n : Nat) (j : Int) (out : j< -2*↑(n+1:Nat) ∨ 0<j) :
    single.install n j=false := by
  change frame Counter.one (1*(n+1)) j=false
  rw [Nat.one_mul,frame]
  rcases out with lo|hi
  · exact (Center.single.after _).2 _ (by omega)
  have h := Cascade.ahead Counter.one 0
    (fun i a => by simp [Counter.one,show i≠0 by omega]) (n+1) (-j) (by omega)
  rwa [Cascade.frame,show (0:Int)+↑(n+1:Nat)- -j=j+↑(n+1:Nat) by omega] at h

end Rule30.HeadContact
