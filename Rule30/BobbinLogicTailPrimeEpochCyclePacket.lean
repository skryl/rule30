import Rule30.BobbinLogicTailPrimeEpochCycleCaller
import Rule30.BobbinLogicTailPrimeEpochCycleWitness

/-!
The three-cell command can be run concurrently with a growing
alphabet of noncommuting full suffix operations. Every packet uses
one physical row, with no interventions on the remaining payload.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
open RingScan
open Ruler (frame)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {r k i j t n : Nat}

def packet (x : Row) (r k i : Nat) := history x r i (pace k)
def move (x : Row) (r k i : Nat) := fillTrace (packet x r k i)

theorem extractOpen (e : history x r i n=history x r j n) (l : t<n) :
    choose x (r+1) (i+t)=choose x (r+1) (j+t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [history,history,List.cons.injEq] at e
    by_cases q : t=n
    · rw [q,wire,wire,a,a,b,b,←opened,←opened,e.1]
    exact ih e.2 (by omega)

structure Packets (x : Row) (r k : Nat) : Prop where
  ready : Returns x (r+1) (2^(k+1))
  unique : ∀ {i j}, i<2^(k+1) → j<2^(k+1) →
    packet x r k i=packet x r k j → i=j

theorem fromCaller (h : Drive x r 1 k) : Packets x r k := by
  refine ⟨caller h,?_⟩
  intro i j a b e
  apply h.anti.separate a b
  intro t l
  simp only [Nat.one_mul]
  exact extract e (by rw [pace];omega)

theorem fromCarry (h : Drive x (r+1) 1 (k+1)) : Packets x r k := by
  refine ⟨controls h,?_⟩
  intro i j a b e
  apply primitive h a b
  intro t l
  exact extractOpen e (by rw [pace];omega)

theorem Packets.loop (h : Packets x r k) (i : Nat) :
    packet x r k (i+2^(k+1))=packet x r k i := by
  have z : Through (frame x i) (frame x (i+2^(k+1))) r := by
    rw [Ruler.add]
    exact fun _ l => (h.ready.phase i) _ (by omega)
  rw [packet,packet,offset,offset x r i]
  exact (z.equal 0 _).symm

theorem Packets.call (h : Packets x r k) (i : Nat) (s : Tape) :
    frame (seed x (r+1) i s) (pace k) =
    seed x (r+1) (i+1) (move x r k i s) := by
  rw [packed,packed]
  apply determine
  · intro z l
    rw [(header x r 1 i s).time _ z l,←Ruler.add,Nat.one_mul,Nat.one_mul,
      show i+pace k=i+1+2^(k+1)*8 by rw [pace,Nat.mul_comm 8];omega,Ruler.add]
    exact (((h.ready.phase (i+1)).times 8) z (by omega)).symm
  have u := receive (install x r 1 i s) r 0 (pace k)
  rw [Nat.zero_add,Ruler.origin,suffix,(header _ _ _ _ _).equal,←offset,Nat.one_mul] at u
  exact u

theorem Packets.live (h : Packets x r k) (i : Nat) (s : Tape) (j : Nat) :
    let payload := fun t => tail (frame (seed x (r+1) i s) (pace k*t)) r
    payload (j+1)=move x r k (i+j) (payload j) := by
  dsimp only
  have f : Before (frame (seed x (r+1) i s) (pace k*j)) (frame x (i+j)) (r+1) := by
    have l := ((h.ready.phase i).replace (before (frame x i) (r+1) s)).strobe j
    rw [Ruler.add]
    intro z e
    exact (l z (by omega)).symm.trans (((before _ _ _).later j) z e)
  let y := frame (seed x (r+1) i s) (pace k*j)
  have e : y=seed x (r+1) (i+j) (tail y r) := by
    rw [packed,install,Nat.one_mul]
    exact determine (fun _ l => f _ (by omega)) rfl
  rw [Nat.mul_succ,Ruler.add]
  change tail (frame y (pace k)) r=move x r k (i+j) (tail y r)
  conv => lhs;rw [e,h.call,packed,suffix]

theorem Packets.witness (h : Packets x r k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (l : i≠j) :
    ∃s : Tape, (∀n≥2*pace k,s n=false) ∧ ∃n<2*pace k,
      tail (frame (seed x (r+1) i s) (pace k)) r n≠
      tail (frame (seed x (r+1) j s) (pace k)) r n := by
  have z := bounded (u:=packet x r k i) (v:=packet x r k j)
    (by rw [packet,packet,span,span]) (fun q => l (h.unique a b q))
  have v : (packet x r k i).length=pace k := span _ _ _ _
  rw [v] at z
  obtain ⟨s,g,n,u,e⟩ := z
  exact ⟨s,g,n,u,by rw [h.call,h.call,packed,packed,suffix,suffix];exact e⟩

theorem Packets.order (h : Packets x r k) (a : i<2^(k+1)) (b : j<2^(k+1))
    (l : i≠j) :
    ∃s : Tape, (∀n≥4*pace k,s n=false) ∧ ∃n<4*pace k,
      move x r k i (move x r k j s) n≠move x r k j (move x r k i s) n := by
  have q : (packet x r k i).length=(packet x r k j).length := by
    rw [packet,packet,span,span]
  have z := bounded (u:=packet x r k i ++ packet x r k j)
    (v:=packet x r k j ++ packet x r k i)
    (by rw [List.length_append,List.length_append,q])
    (fun e => l (h.unique a b (List.append_inj e q).1))
  have v : 2*(packet x r k i ++ packet x r k j).length=4*pace k := by
    rw [List.length_append,packet,packet,span,span];omega
  rw [v] at z
  obtain ⟨s,g,n,u,e⟩ := z
  rw [joined,joined] at e
  exact ⟨s,g,n,u,e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle.Port
