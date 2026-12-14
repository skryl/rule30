import Rule30.WatchHeadSlotsPair

/-!
Two ordinary rows with equal amounts, identical first charge and
different second charge. Choose any finite odd occupancy word x.
In the second copy preallocate exactly the slot k that the first
copy would allocate second. The two earlier tests of the amount,
the complete countdown and the timing of the next read agree.
-/
namespace Rule30.HeadSlots
open HeadRates (shift)
open HeadContact (Train)
open Ruler (frame)

def later (x : Nat) := free (x+2^free x)
def reserve (x : Nat) := x+2^later x

theorem masked (x : Nat) : free (reserve x)=free x := by
  have e := farther x
  obtain ⟨m,z⟩ := index x
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le (show free x+1≤later x from e)
  have q : reserve x+1=2^free x*(2*(m+2^d)+1) := by
    rw [reserve,v,Nat.pow_add,Nat.pow_succ,show 2*(m+2^d)+1=2*m+1+2*2^d by omega,
      Nat.mul_add (2^free x),←z,←Nat.mul_assoc]
    omega
  rw [free,q,least]

theorem second (x : Nat) : later x<later (reserve x) := by
  have a := farther (x+2^free x)
  rw [later,later,masked]
  exact (show free (x+2^free x)<free (reserve x+2^free x) by
    rw [show reserve x+2^free x=x+2^free x+2^free (x+2^free x) by unfold reserve later;omega]
    exact a)

theorem reserveBit (x i : Nat) :
    (reserve x).testBit i=(if i=later x then true else x.testBit i) := by
  have e : free x<later x := farther _
  have b := allocated (x+2^free x) i
  change ((x+2^free x)+2^later x).testBit i=(
    if i=later x then true else (x+2^free x).testBit i) at b
  rw [show x+2^free x+2^later x=reserve x+2^free (reserve x) by rw [masked,reserve];omega,
    allocated,masked,allocated] at b
  by_cases u : i=free x
  · rw [u,(first _).1,if_neg (by omega)]
    have a := (first (reserve x)).1
    rwa [masked] at a
  simpa only [if_neg u] using b

def entry (a x : Nat) := seed a a (x/2)
def chargeState (x : Nat) : State := ⟨x+2^free x,0⟩
def date (x : Nat) := 46*2^free x

theorem equalStart (a x : Nat) (odd : x%2=1) :
    let s := State.mk x 0
    let n := origin a (price x)
    Engine (entry a x) 0 n s ∧ s.u n=a ∧ s.v n=a ∧
      entry a x=(train n).phase x := by
  have h := initial a a (x/2) (Nat.le_refl _)
  dsimp only [input,start] at h
  have f : 2^(a-a+1)*(x/2+1)-1=x := by simp;omega
  rw [f] at h
  dsimp only
  rw [Nat.sub_self] at h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have q := h.1.exactRow
  funext i
  simpa [HeadRates.shift,State.phase,entry] using congrFun q i

theorem ordinary (a x t : Nat) (odd : x%2=1) :
    let k := later x
    let j := (train (origin a (price x))).ray k
    let p := frame (entry a x) t
    let q := frame (entry a (reserve x)) t
    date x=date (reserve x) ∧ p j≠q j ∧ ∀ l,j<l → l<372 → p l=q l := by
  have e : 0<free x := by
    exact (equalStart a x odd).1.valid.limit
  have g : (reserve x)%2=1 := by
    have u := (first (reserve x)).2 0 (by rw [masked];omega)
    simpa using u
  have h := (equalStart a x odd).2.2.2
  have k := (equalStart a (reserve x) g).2.2.2
  dsimp only
  rw [h,k]
  exact ⟨by rw [date,date,masked],compare _ _ _ _ _⟩

theorem follow (a x : Nat) (odd : x%2=1) :
    let s := chargeState x
    let t := date x
    let n := origin a (price x)
    let y := run (entry a x) t
    Engine y t n s ∧ s.u n=a+free x ∧ s.v n=a+free x ∧
      hits n (frame (shift y t) 46) (later x) ∧
      s.next.u n=a+free x+later x ∧ s.next.v n=a+free x := by
  obtain ⟨g,b,c,_⟩ := equalStart a x odd
  obtain ⟨h,u,v,_,_⟩ := g.cycle rfl
  rw [Nat.zero_add] at h
  obtain ⟨_,_,f,k⟩ := h.valid.issue rfl
  dsimp only at *
  rw [b] at u
  rw [c] at v
  rw [u] at f
  rw [v] at k
  exact ⟨h,u,v,(h.lookup rfl).2.2.2.1,f,k⟩

theorem fork (a x : Nat) (odd : x%2=1) :
    let p := chargeState x
    let q := chargeState (reserve x)
    let n := origin a (price x)
    let m := origin a (price (reserve x))
    let t := date x
    let y := run (entry a x) t
    let z := run (entry a (reserve x)) t
    Engine y t n p ∧ Engine z t m q ∧
      p.u n=q.u m ∧ p.v n=q.v m ∧
      hits n (frame (shift y t) 46) (later x) ∧
      hits m (frame (shift z t) 46) (later (reserve x)) ∧
      p.next.u n<q.next.u m ∧ p.next.v n=q.next.v m := by
  have l : 0<free x := (equalStart a x odd).1.valid.limit
  have e : (reserve x)%2=1 := by
    have u := (first (reserve x)).2 0 (by rw [masked];omega)
    simpa using u
  obtain ⟨p,b,c,d,f,g⟩ := follow a x odd
  obtain ⟨q,t,u,v,w,z⟩ := follow a (reserve x) e
  have h := (ordinary a x 0 odd).1
  rw [←h] at q v
  rw [masked] at t u w z
  have i := second x
  exact ⟨p,q,b.trans t.symm,c.trans u.symm,d,v,by omega,g.trans z.symm⟩

end Rule30.HeadSlots
