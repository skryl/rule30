import Rule30.CompassGrowthCounterTimerProgram

/-!
A direct sparse launch with an even gap to the first occupied cell.
Its left endpoint is distant enough that the moving marker also
measures the selected operand at a fixed physical detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Beacon
open Scale.Fresh (Ready)

def prior (k m t : Nat) := t.log2+1-level k m
def length (m : Nat) := 2*m+6
def residual (m a : Nat) := m-a+2

variable {k : Nat} (p : Program k) (c : State k) (t : Nat)

def base := prior k (total c) t
def gap := residual (total c) (amount p c)
def ray : Int := -(base c t:Int)-↑(length (total c))
def tip : Int := -(base c t:Int)-2*↑(gap p c)
def origin := t+base c t+length (total c)-1

def span :=
  let b := radix k (base c t) (total c)
  base c t+2*(b*pack b c.pc.val (total c) (length (total c))+gap p c)

def row : Window :=
  ⟨fun i => decide (i= -(span p c t:Int) ∨ i=tip p c t ∨ i=tip p c t+1 ∨ i=0),
    span p c t⟩

def first := t+1+2*amount p c

theorem sizes :
    let a := pulse k (base c t) (total c)
    t<a ∧ 2*total c+4<a ∧ gap p c<a ∧ length (total c)<radix k (base c t) (total c) := by
  let i := base c t+level k (total c)
  have f : t.log2+1≤i ∧ 2*total c+4≤i := by unfold i base prior level;omega
  have d : t<2^i := by
    by_cases h : t=0
    · rw [h];exact Nat.two_pow_pos _
    exact (Nat.log2_lt h).mp (by omega)
  have g : i<2^i := Nat.lt_two_pow_self
  change t<2^i ∧ 2*total c+4<2^i ∧ gap p c<2^i ∧ length (total c)<2*2^i
  unfold gap residual length
  omega

theorem room : origin c t+first p c t<span p c t := by
  let b := radix k (base c t) (total c)
  let h := pack b c.pc.val (total c) (length (total c))
  have e : 2≤h := by unfold h pack length;omega
  have g : b*2≤b*h := Nat.mul_le_mul_left _ e
  obtain ⟨f,r,_,d⟩ := sizes p c t
  have l := bounds p c
  have y : b=2*pulse k (base c t) (total c) := rfl
  change origin c t+first p c t<base c t+2*(b*h+gap p c)
  unfold origin first length
  omega

theorem location :
    (↑(origin c t):Int)+ray c t+1=t ∧
      (↑(origin c t):Int)+tip p c t=first p c t ∧
      tip p c t-ray c t=2*↑(amount p c)+2 ∧
      tip p c t+1<0 := by
  have e := bounds p c
  unfold origin ray length tip gap residual first
  omega

theorem geometry :
    -(span p c t:Int)<ray c t ∧ ray c t<tip p c t ∧ tip p c t+1<0 := by
  have g := location p c t
  have l := room p c t
  unfold first at *
  omega

theorem ready : Ready (row p c t).data (-↑(span p c t)) := by
  have e := geometry p c t
  refine ⟨⟨by simp [row],?_⟩,?_⟩ <;> intro i h <;>
    simp only [row,decide_eq_false_iff_not] <;> omega

theorem top : Stored.Clock.Top (row p c t).data :=
  ⟨by simp [row],(ready p c t).high⟩

theorem fields :
    (row p c t).width=span p c t ∧
      (row p c t).field k=⟨base c t,c.pc.val,total c,length (total c)⟩ := by
  have e : (row p c t).width=span p c t := measured (ready p c t) (Nat.le_refl _)
  refine ⟨e,?_⟩
  obtain ⟨_,_,a,d⟩ := sizes p c t
  rw [Window.field,e]
  exact unpack (Nat.le_of_lt_succ c.pc.isLt) d a

theorem fits : Fits p c (row p c t) (tip p c t) := by
  obtain ⟨w,e⟩ := fields p c t
  obtain ⟨l,g,d⟩ := geometry p c t
  have f : ((row p c t).field k).ray=ray c t := by rw [e];rfl
  have a := location p c t
  refine ⟨by rw [w];exact ready p c t,?_,by rw [e],by rw [w,f];exact l,
    by omega,?_,?_,?_,?_,?_⟩
  · rw [e,Header.pc]
    simp [Nat.mod_eq_of_lt c.pc.isLt]
  · rw [e,w]
    let b := radix k (base c t) (total c)
    let h := b*pack b c.pc.val (total c) (length (total c))
    change -(↑(base c t+2*(h+gap p c):Nat):Int)+2*↑h= -(base c t:Int)-2*↑(gap p c)
    omega
  · rw [f]
    refine ⟨g,by simp [row],by simp [row],?_⟩
    intro i hi hj
    simp only [row,decide_eq_false_iff_not]
    omega
  · rw [f]
    simp only [row,decide_eq_false_iff_not]
    omega
  · rw [f,e]
    change _≤(length (total c):Int)
    have y := bounds p c
    unfold length
    omega
  rw [f]
  exact Or.inr a.2.2.1

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Beacon
