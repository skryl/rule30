import Rule30.CouplerTrailBoard

/-! The real generated bit, its echoes and their timing. -/
namespace Rule30.Coupler.Corridor.Trail
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase

def visit (w : Word) (a b : Bool) (k : Nat) := q.P*(stamp (records w a b) (date w.length)+2^(rankAt w.length+2)*k)
def track (w : Word) (a b : Bool) (r t : Nat) := Terminal.ray (depth w a b r)+↑t

variable (w : Word) (a b : Bool) (r : Nat)

theorem landed :
    Landing (upper w a b r) (depth w a b r) q (rankAt w.length) (atStep w a b (date w.length)) (copies w a b r) := by
  intro i _
  rw [←Terminal.retained _ (depth w a b r) _ _ (by unfold Terminal.ray;omega),(timings w a b r).2,
    show pin (depth w a b r)+↑i=
      center w a b r+(q.tap (rankAt w.length+1)+↑i)+↑(q.P*duration w a b r:Nat) by
        unfold center Terminal.ray;rw [(timings w a b r).2];omega]
  change run (row w a b r) (q.P*duration w a b r)
    (center w a b r+(q.tap (rankAt w.length+1)+↑i)+↑(q.P*duration w a b r:Nat))=q.stream _ (q.tap (rankAt w.length+1)+↑i)
  rw [retained _ _ _ _ _ _ (by omega),echo]

theorem dates : visit w a b (copies w a b r)=length (depth w a b r) := by
  rw [(timings w a b r).2,strobe];rfl

theorem later (k l : Nat) (h : k<l) : visit w a b k<visit w a b l :=
  Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)) _) Bobbin.positive

theorem recurrence (k : Nat) :
    run (row w a b r) (visit w a b k) (track w a b r (visit w a b k))=(a==b) := by
  have h : live source (input w a b) (date w.length) := fun _ l => active a b w _ (by omega)
  have eq : launch 0 (input w a b)+(stamp (records w a b) (date w.length)+2^(rankAt w.length+2)*k)=
      echoAt (rankAt w.length) (atStep w a b (date w.length)) k := by
    rw [Bobbin.stamp,←Nat.add_assoc,←Nat.add_assoc]
    exact congrArg (fun m => m+skip (rankAt w.length) false+2^(rankAt w.length+2)*k) (Focus.Path.reaches h).2
  rw [track,show Terminal.ray (depth w a b r)=center w a b r+q.tap (rankAt w.length+1) by unfold center;omega,
    visit,retained _ _ _ _ _ _ (Int.le_refl _),eq,Bool.eq_iff_iff,
    Terminal.echoed]
  obtain ⟨u,v,_⟩ := generated w a b
  rw [v]
  simp

theorem firstSample :
    moment (records w a b) (date w.length)<visit w a b 0 ∧
    visit w a b 0≤moment (records w a b) (date w.length+1) ∧
    (a=b → visit w a b 0<moment (records w a b) (date w.length+1)) := by
  have h : date w.length<Bobbin.third (records w a b) := by
    have u := (lookup a b).1
    rw [Bobbin.third,Bobbin.finish,records,List.length_append,width,
      show (tail a b).length=6 by rfl,printed,List.flatMap_append,
      List.length_append,←printed,←printed,field,←old,date]
    omega
  have v := Bobbin.schedule (records w a b) (date w.length) h
  rw [visit,Nat.mul_zero,Nat.add_zero]
  refine ⟨v.1,v.2.1,fun e => v.2.2 ?_⟩
  rw [Bobbin.sampleBit _ _ h]
  exact (head a b w).mpr (fun g => (answer a b w).mp g e)

theorem arrival : run (row w a b r) (length (depth w a b r)) (pin (depth w a b r))=(a==b) := by
  have v := recurrence w a b r (copies w a b r)
  rw [dates,track,Terminal.ray,Int.sub_add_cancel] at v
  exact v

theorem delayed : visit w a b 0<length (depth w a b r) := by
  rw [←dates]
  exact later w a b _ _ (Nat.lt_of_lt_of_le (Nat.add_pos_left (Nat.two_pow_pos _) _) (count w a b r))

end Rule30.Coupler.Corridor.Trail
