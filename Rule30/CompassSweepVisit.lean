import Rule30.CompassSweepEvent

/-!
Every listed stage occurs on a physical row of the same orbit.
Its operands still have their input values. Even after many
promotions the write at the final stage is exactly the bit retained
in the returned pair of words.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
open Gray (state index)
open HeadContact (Stops)
open Ruler (frame)
variable (q : Panel)

def offset (n i : Nat) := ((zeros n i).map q.delay).sum
def atStage (n i : Nat) := frame (q.row n) (q.offset n i)

theorem first {n j : Nat} (h : j=index n) : q.offset n j=0 := by
  rw [offset,empty (Nat.le_of_eq h)];rfl

theorem push {n j i : Nat} (h : j=index n) (p : j<i) :
    q.offset n i=q.delay j+q.offset (n+2^j) i := by
  rw [offset,reduced h p,List.map_cons,List.sum_cons];rfl

theorem visit {n i : Nat} (v : i ∈ path n) :
    ∃ m, i=index m ∧ q.atStage n i=q.row m ∧ target m=target n ∧
      q.time n=q.offset n i+q.time m+q.offset n i ∧
      ∀ a≥i, (state m).record a=(state n).record a := by
  induction n using command with
  | finish n j h p =>
    rw [singleton h p,List.mem_singleton] at v
    subst i
    exact ⟨n,h,by rw [atStage,q.first h,Ruler.origin],rfl,by simp [q.first h],fun _ _ => rfl⟩
  | again n j h p ih =>
    rw [(descend h p).1,List.mem_cons] at v
    rcases v with rfl|v
    · exact ⟨n,h,by rw [atStage,q.first h,Ruler.origin],rfl,by simp [q.first h],fun _ _ => rfl⟩
    have a := (addresses _ _).mp v
    have g := (Gray.promoted h).1
    have l : j<i := by
      by_cases b : i<index (n+2^j)
      · rw [small b] at a
        simp at a
      omega
    obtain ⟨m,e,u,w,z,t⟩ := ih v
    refine ⟨m,e,?_,w.trans (promote h p),?_,fun a b => (t a b).trans ((q.feeds h).2.2 a (by omega))⟩
    · rw [atStage,q.push h l,Ruler.add,q.enter h]
      exact u
    rw [q.push h l,q.inside h p]
    omega

theorem tested {n i : Nat} (v : i ∈ path n) :
    let x := q.atStage n i
    Stops x q.source (q.distance i) ∧
      q.offset n i+q.sample i 1<q.time n ∧
      q.test x i=mismatch n i ∧ q.test x i=decide (i<target n) ∧
      q.peer x i=(state n).record (i+1) ∧
      (q.result x i ^^ q.bias i)=(!(state n).record i) := by
  obtain ⟨m,h,u,w,z,t⟩ := q.visit v
  dsimp only
  rw [u]
  have a := (q.stage h).2.1
  rw [q.operand h,(q.physical h).2.2.2,q.tentative h,t i (by omega),t (i+1) (by omega)]
  exact ⟨q.stop h,by omega,by rw [(q.decision h).1,mismatch,mismatch,t i (by omega),
    t (i+1) (by omega)],by rw [(q.decision h).2,w],rfl,rfl⟩

theorem written (n : Nat) :
    let k := target n
    let x := q.atStage n k
    q.time n=q.offset n k+q.last k+q.offset n k ∧ q.test x k=false ∧
      q.offset n k+q.actionTime k<q.time n ∧
      (q.result x k ^^ q.bias k)=(state (step n)).record k ∧
      ∀ i, (state (step n)).record i=((state n).record i ^^ decide (i=k)) := by
  have v : target n ∈ path n := (addresses ..).mpr ⟨Nat.le_refl _,(valid n).1⟩
  obtain ⟨m,h,_,w,z,_⟩ := q.visit v
  obtain ⟨_,_,e,_,_,p⟩ := q.tested v
  have a := q.window (target n)
  rw [q.outside h w.symm] at z
  dsimp only at *
  exact ⟨z,e.trans (equal _),by omega,by rw [p,change];simp,change n⟩

end Rule30.Rotor.Front.Pair.Compass.Sweep.Panel
