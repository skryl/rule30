import Rule30.CouplerCopyVeto

/-! The station at 0 recognizes the presence of a generated marker in
this live two-branch family. There are arbitrarily many *actual* earlier
copies. The calendar selects one regenerated head in advance. -/
namespace Rule30.Coupler.Copy
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move)
open Queue.Flare.Focus.Path (state live plus successor)
open Ruler (frame)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Copper
open Flag (mark carries front scan scanned)
open CTS (halted)
set_option maxRecDepth 4096

open Repetition (Failed Broken)
variable (n : Nat) (b : Bool)

theorem later : tick n<due n := by
  unfold due GuardFork.Socket.due tick
  omega

theorem announced : First (x n false) 0 (due n) ∧ Broken (run (x n false)) 0 (due n+1) := by
  rw [mounted]
  let q := socket n
  let v := input n false
  have a := q.firstReport (arm n false)
  refine ⟨⟨(atZero _).mp a.1,fun t l e => a.2 t l ((atZero _).mpr e)⟩,?_⟩
  have p := q.panel v
  have g := (Copper.announce p (Copper.clean p.1 q.reserved) (q.contact (arm n false))).2
  simp only [Broken,GuardFork.Socket.start,Copper.translate,Int.add_zero]
  exact g

theorem silent (t : Nat) : ¬hit (run (x n true) t) 0 := by
  rw [mounted,←atZero]
  exact (socket n).never (arm n true) _

theorem pair : (∃ t,hit (run (x n b) t) 0) ↔ ∃ i,carries (current n b i).tape := by
  rw [marker]
  cases b
  · exact iff_of_true ⟨_,(announced n).1.1⟩ rfl
  exact iff_of_false (fun ⟨t,e⟩ => silent n t e) (by decide)

theorem heartbeat : Failed (run (x n b)) 0 ↔ ∃ i,carries (current n b i).tape := by
  rw [mounted,marker]
  exact (socket n).broken (arm n b)

theorem veto (t : Nat) : ¬hit (trial n false t) 0 := by
  rw [hit,sameColumn n false _ (by decide),sameColumn n false _ (by decide)]
  exact silent n t

theorem voted : Failed (trial n b) 0 ↔ b=true := by
  have h : Failed (trial n b) 0 ↔ Failed (run (x n (!b))) 0 := by
    simp only [Failed,sameColumn n b _ (by decide : (0:Int)≤41)]
  rw [h,heartbeat,marker]
  cases b <;> decide

theorem missed (m : Nat) (h : m<dropped n) :
    let j := visit m
    (current n false j).tape=mark ∧ trace n m=mark ∧
    (current n false (j+2)).tape=[true,false] ∧
    (current n false (j+3)).tape=false::mark ∧
    (current n false (j+4)).tape=mark ∧
    time n false j<time n false (j+1) ∧ time n false (j+1)<time n false (j+2) ∧
    time n false (j+2)<time n false (j+3) ∧ time n false (j+3)<tick n ∧
    (∀ t≤tick n, ¬hit (run (x n false) t) 0) ∧
    (∀ t, t+13≤tick n → run (x n false) (t+13) 0=run (x n false) t 0) := by
  have a : visit m+3<command n := by rw [←selected];unfold visit;omega
  obtain ⟨u,v,w⟩ := pending n m
  have e := later n
  exact ⟨by rw [renewed];rfl,received n m h,u,v,w,sooner n false (by omega),
    sooner n false (by omega),sooner n false (by omega),incoming n false a,
    fun t l => (announced n).1.2 t (by omega),
    fun t l => (announced n).2.2.2.2 t (by omega)⟩

theorem selectedCopy :
    0<dropped n ∧ command n=visit (dropped n) ∧
    (current n false (command n)).tape=mark ∧
    (current n false (command n-2)).tape=[true,false] ∧
    (current n false (command n-1)).tape=false::mark ∧
    pin n false (command n)=origin n ∧ time n false (command n)=tick n ∧
    data n false (command n)=false := by
  have e : command n=visit (3*n)+4 := by unfold command visit;omega
  refine ⟨by unfold dropped;omega,(selected n).symm,by rw [actual];rfl,?_,?_,
    selectedPin n false,date n false,?_⟩
  · rw [show command n-2=visit (3*n)+2 by omega]
    exact (pending n _).1
  · rw [show command n-1=visit (3*n)+3 by omega]
    exact (pending n _).2.1
  rw [data,date,selectedPin,contact]

theorem sound (t : Nat) (a : hit (run (x n b) t) 0) :
    b=false ∧ tick n<t ∧ (current n b (command n)).tape=mark := by
  have e := (marker n b).mp ((pair n b).mp ⟨t,a⟩)
  subst b
  have l := later n
  exact ⟨rfl,Nat.lt_of_not_ge fun h => (announced n).1.2 t (by omega) a,by rw [actual];rfl⟩

end Rule30.Coupler.Copy
