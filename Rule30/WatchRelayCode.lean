import Rule30.WatchRelayPrime

/-!
All stage depths, commands, inputs and continuation programs use
one left period and one right period. The finite patch has an
explicit start and length. A multiple of five in the running time
also gives the same absolute left phase.
-/
namespace Rule30.Watched.Control.FeedRail

def base (n a : Nat) : Int := 1+↑n-↑a
def patch (n a : Nat) (p : Rail) (x : Nat) :=
  List.ofFn fun i : Fin (a+x.log2+1) => shift n (build p x) (base n a+↑i.val)

def encoding (n a : Code Nat) (p : Code Rail) (x : Code Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := base (n w) (a w)
  data w := patch (n w) (a w) (p w) (x w)

theorem encoded (n a : Code Nat) (p : Code Rail) (x : Code Nat) (w : List Bool)
    (h : Ground (p w) (a w)) :
    (encoding n a p x).row w=shift (n w) (build (p w) (x w)) := by
  funext i
  rw [Encoding.row]
  by_cases lt : i<base (n w) (a w)
  · rw [if_pos (show i<(encoding n a p x).start w from lt)]
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑(n w)-↑(j+a w) := by
      unfold base at lt
      exact ⟨(↑(n w)-i).toNat-a w,by omega⟩
    rw [shift,show ↑(n w)-↑(j+a w)-↑(n w) = -↑(j+a w) by omega,Control.left,h]
    change wall.read (base (n w) (a w)-(↑(n w)-↑(j+a w))-1).toNat=ground 0 j
    rw [wall_read,show (base (n w) (a w)-(↑(n w)-↑(j+a w))-1).toNat=j by unfold base;omega]
  rw [if_neg (show ¬i<(encoding n a p x).start w from lt)]
  dsimp only [encoding]
  by_cases b : (i-base (n w) (a w)).toNat<(patch (n w) (a w) (p w) (x w)).length
  · rw [dif_pos b]
    simp only [patch,List.get_eq_getElem,List.getElem_ofFn,
      show base (n w) (a w)+↑(i-base (n w) (a w)).toNat=i by omega]
  rw [dif_neg b]
  simp only [patch,List.length_ofFn] at b
  unfold base at b
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑(n w)+(1+↑j) := ⟨(i-↑(n w)-1).toNat,by omega⟩
  rw [shift,show (↑(n w):Int)+(1+↑j)-↑(n w)=1+↑j by omega,Control.right,short _ _ (by omega)]
  simp [Period.read]

theorem aligned {n x z i : Nat} {p : Rail}
    (h : Ground p (n+155*z)) (hi : 155*z≤i) :
    shift n (build p x) (-↑i)=ground 0 i := by
  rw [shift,show -↑i-↑n = -↑((i-155*z)+(n+155*z)) by omega,Control.left,h,
    ←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.FeedRail

namespace Rule30.Watched.Control.Fifteen.Relay

open Store FeedRail
open Twelve.Guard (countFor distance rail)

def endSpan (t : Nat) (ops : List Instruction) :=
  155*(3*countFor t+9+10*ops.length)

theorem final_ground (t : Nat) (ops : List Instruction) :
    Ground (rail t (train ops probe)) (distance t+endSpan t ops) := by
  have a : (Twelve.program (countFor t) (train ops probe)).length=
      30*countFor t+90+100*ops.length := by
    rw [Twelve.program,List.length_append,Twelve.time,List.length_append,
      Twelve.send_time,Store.duration,show (plan probe).length=60 by decide];omega
  have b : span (Twelve.program (countFor t) (train ops probe))=endSpan t ops := by
    rw [span,a,endSpan];omega
  rw [Twelve.Guard.rail,←b]
  apply Ground.prepend
  exact Control.fixed _ (by omega)

def controller (ss : List Stage) (t : Nat) (ops : List Instruction) :=
  compile ss (rail t (train ops probe))

def extent (ss : List Stage) (t : Nat) (ops : List Instruction) :=
  length ss+distance t+31*(t/2)+endSpan t ops

theorem grounded (ss : List Stage) (ops : List Instruction) :
    Ground (controller ss (cost ss) ops) (extent ss (cost ss) ops) := by
  have h := fixed (final_ground (cost ss) ops) ss
  rw [(breadth _).1] at h
  rw [extent,show ∀ a b c d : Nat,a+b+c+d=a+c+(b+d) by intros;omega]
  exact h

theorem programmed (ss : Code (List Stage)) (x : Code Nat) (ops : Code (List Instruction))
    (w : List Bool) :
    let t := fun v => cost (ss v)
    let n := fun v => length (ss v)+distance (t v)
    let c := fun v => controller (ss v) (t v) (ops v)
    let a := fun v => extent (ss v) (t v) (ops v)
    (FeedRail.encoding n a c (fun v => x v <<< 1)).row w=full (ss w) (x w) (ops w) := by
  dsimp only
  rw [FeedRail.encoded _ _ _ _ _ (grounded _ _),shifts]
  rfl

namespace Prime

theorem grounded (k : Nat) (ss : List Stage) (ops : List Instruction) :
    Ground (FeedRail.rewind (trace k) (controller ss (elapsed k ss) ops))
      (extent ss (elapsed k ss) ops) := by
  have h := (fixed (final_ground (elapsed k ss) ops) ss).pulses (trace k)
    (by rw [length_trace,Gate.ready];omega)
  rw [(breadth _).1,span,length_trace] at h
  have a := (breadth ss).2
  have b : extent ss (elapsed k ss) ops =
      31*(Gate.ready k/2)+(length ss+31*(cost ss/2)+(distance (elapsed k ss)+endSpan (elapsed k ss) ops)) := by
    unfold extent elapsed Gate.ready;omega
  rw [b]
  exact h

theorem programmed (k : Code Nat) (ss : Code (List Stage)) (x : Code Nat)
    (ops : Code (List Instruction)) (w : List Bool) :
    let t := fun v => elapsed (k v) (ss v)
    let n := fun v => length (ss v)+distance (t v)
    let c := fun v => FeedRail.rewind (trace (k v)) (controller (ss v) (t v) (ops v))
    let a := fun v => extent (ss v) (t v) (ops v)
    (FeedRail.encoding n a c (fun v => pack (k v+4) (x v))).row w=
      full (k w) (x w) (ss w) (ops w) := by
  dsimp only
  rw [FeedRail.encoded _ _ _ _ _ (grounded _ _ _),shifts]
  rfl

end Prime
end Rule30.Watched.Control.Fifteen.Relay
