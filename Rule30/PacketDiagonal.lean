import Rule30.Forward
import Rule30.GrowingWord
import Rule30.DiagonalSweep

/-!
A suffix made of independently chosen 228-digit words. The second
component of its first digit can store a register. Two other raw
bits read out the command's alternatives. Every active row of the
456-cell packet reader presents exactly this diagonal suffix.
-/
namespace Rule30.Diagonal.Packets
open Packet Plan.Packed
open Forward (Op packet state Ready)

abbrev Stream := Nat → Op

/-- The chunk at offset j in a 456-cell packet, sampled in one
of its twelve phases. The command's 228 digits all use this table. -/
def letter (c : Op) (j : Nat) : Digit :=
  let w := evolve (join 1 456 (packet c) 1) (j%12)
  (w.testBit (455-2*j),w.testBit (456-2*j))

def command (c : Op) : List Digit :=
  List.ofFn fun j : Fin 228 => letter c j.val

set_option maxRecDepth 10000

theorem length (c : Op) : (command c).length = 228 := by simp only [command,List.length_ofFn]

def stream (w : Stream) : Tape := fun t => letter (w (t/228)) (t%228)

def marked (x : Bool) (w : Stream) : Tape := fun t =>
  if t=0 then (true,x) else stream w t

theorem concat (w : Stream) :
    stream w = GrowingWord.append (command (w 0)) (stream (fun n => w (n+1))) := by
  funext i
  by_cases lt : i<228
  · rw [GrowingWord.inside _ _ _ (by rw [length];exact lt)]
    simp only [command,List.getElem_ofFn,stream,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
  rw [show i=(command (w 0)).length+(i-228) by rw [length];omega,
    GrowingWord.beyond,length]
  unfold stream
  rw [show (228+(i-228))/228=(i-228)/228+1 by omega,
    show (228+(i-228))%228=(i-228)%228 by omega]

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem commands (c : Op) :
    letter c 0 = (true,true) ∧ (letter c 125).2 = Forward.act c false ∧
    (letter c 70).1 = Forward.act c true := by decide +revert +kernel

theorem raw (w : Stream) (x : Bool) (k : Nat) :
    (marked x w (228*k+125)).2 = Forward.act (w k) false ∧
    (marked x w (228*k+70)).1 = Forward.act (w k) true := by
  have e (u : Nat) (pos : 0<u) (lt : u<228) :
      marked x w (228*k+u) = letter (w k) u := by
    rw [marked,if_neg (by omega),stream,
      show (228*k+u)/228=k by omega,show (228*k+u)%228=u by omega]
  rw [e _ (by decide) (by decide),e _ (by decide) (by decide)]
  exact (commands _).2

private theorem cycle (c d : Op) :
    agree 456 (evolve (join 1 456 (packet c) (packet d)) 12) (packet c) = true ∧
    agree 433 (evolve (join 1 456 (packet c) 1) 12) (packet c) = true ∧
    (packet c).testBit 455 = true ∧ (packet c).testBit 0 = true := by
  decide +revert +kernel

variable {r : Row} {a : Int} {s : Bool} {w : Stream}

theorem chunk (h : Ready r a s w) (n : Nat) :
    Has r (a-456*(↑n+1)) 456 (packet (w n)) := h.tape n

theorem edge (h : Ready r a true w) (n : Nat) : r (a-456*n) = true := by
  cases n with
  | zero => simpa using Forward.read h
  | succ n =>
    have q := chunk h n 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,(cycle _ 0).2.2.2] at q
    rw [show a-456*↑(n+1:Nat) = a-456*(↑n+1) by omega]
    exact q.symm

theorem border (h : Ready r a s w) : r (a-1) = true := by
  have e := chunk h 0 455 (by decide)
  rw [(cycle _ 0).2.2.1,show a-456*(↑(0:Nat)+1)+↑(455:Nat)=a-1 by omega] at e
  exact e.symm

/-- Twelve ticks restore every packet up to the light-cone cut at
the head. No physical assumptions to the right of the head. -/
theorem returns (h : Ready r a true w) (m : Int) (le : m ≤ a-12) :
    run r 12 m = r (m-12) := by
  let k := (a-m+11).toNat/456
  let j := a-456*(↑k+1)
  let i := (m-12-j).toNat
  have e : j+↑i=m-12 := by unfold i j k;omega
  have f : j+↑(12:Nat)+↑i=m := by omega
  have lt : i<456 := by unfold i j k;omega
  have q : Has r j 456 (packet (w k)) := chunk h k
  have base := q i lt
  rw [e] at base
  by_cases z : k=0
  · have g : Has r (j+↑(456:Nat)) 1 1 := by
      intro t ht
      rw [show t=0 by omega,show j+↑(456:Nat)+↑(0:Nat)=a by unfold j;omega,Forward.read h]
      rfl
    have u := ((q.append g).after (m:=433) 12 (by decide)).replace
      (Nat.le_refl _) (cycle (w k) 0).2.1 i (by unfold i j;omega)
    rw [f] at u
    exact u.symm.trans base
  have g : Has r (j+↑(456:Nat)) 456 (packet (w (k-1))) := by
    rw [show j+↑(456:Nat)=a-456*(↑(k-1:Nat)+1) by unfold j;omega]
    exact chunk h _
  have u := ((q.append g).after (m:=456) 12 (by decide)).replace
    (Nat.le_refl _) (cycle _ _).1 i lt
  rw [f] at u
  exact u.symm.trans base

theorem returns_many (h : Ready r a true w) (k : Nat) (m : Int) (le : m ≤ a-12*k) :
    run r (12*k) m = r (m-12*k) := by
  induction k generalizing m with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    have e : run (run r (12*k)) 12 m = run (fun i => r (i-12*k)) 12 m :=
      light_cone (fun i _ up => ih i (by omega))
    have sh (n : Nat) (i : Int) :
        run (fun u => r (u-12*k)) n i = run r n (i-12*k) := by
      induction n generalizing i with
      | zero => rfl
      | succ n step =>
        rw [run,run,Rule30.step,Rule30.step,step,step,step,
          show i-1-12*k=i-12*k-1 by omega,show i+1-12*k=i-12*k+1 by omega]
    rw [e,sh,returns h _ (by omega)]
    congr 1;omega

def readAt (r : Row) (a : Int) (t : Nat) : Digit :=
  (run r t (a-t-1),run r t (a-t))

private theorem at_true (h : Ready r a true w) (t : Nat) :
    readAt r a t = stream w t := by
  let k := t/228
  let u := t%228
  let z := t%12
  let base := a-456*(↑k+1)
  have e : Has r (base+↑(456:Nat)) 1 1 := by
    intro i hi
    rw [show i=0 by omega,
      show base+↑(456:Nat)+↑(0:Nat)=a-456*k by unfold base;omega,edge h]
    rfl
  have q := ((chunk h k).append e).after (m:=457-2*z) z (by omega)
  have p := q (455-2*u) (by unfold z u;omega)
  have b := q (456-2*u) (by unfold z u;omega)
  have phase : u%12=z := by unfold u z;omega
  have shift : 12*(t/12)+z=t := by unfold z;omega
  have sh (l : Int) (le : l ≤ a-t) :
      run r t l = run r z (l-12*(t/12:Nat)) := by
    conv => lhs;rw [← shift,run_add]
    have g : run (run r (12*(t/12))) z l =
        run (fun j => r (j-12*(t/12:Nat))) z l :=
      light_cone (fun j _ up => returns_many h _ j (by omega))
    have tr (n : Nat) (i : Int) :
        run (fun j => r (j-12*(t/12:Nat))) n i = run r n (i-12*(t/12:Nat)) := by
      induction n generalizing i with
      | zero => rfl
      | succ n ih =>
        rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
          show i-1-12*(t/12:Nat)=i-12*(t/12:Nat)-1 by omega,
          show i+1-12*(t/12:Nat)=i-12*(t/12:Nat)+1 by omega]
    rw [g,tr]
  rw [readAt,sh _ (by omega),sh _ (by omega)]
  change _ = letter (w k) u
  unfold letter
  dsimp only
  rw [phase,p,b]
  congr 2 <;> unfold z u k <;> omega

theorem diagonal (h : Ready r a s w) (t : Nat) :
    readAt r a t = marked s w t := by
  cases t with
  | zero =>
    simp only [readAt,run,Int.natCast_zero,Int.sub_zero,marked,if_true,border h,Forward.read h]
  | succ t =>
    let q := Forward.put r a true
    have g : Ready q a true w := Forward.replace h _
    have same (i : Int) (hi : i ≤ a-1) : run r 1 i = run q 1 i := by
      rw [run,run,run,run,Rule30.step,Rule30.step]
      unfold q Forward.put localRule
      rw [if_neg (by omega),if_neg (by omega)]
      by_cases eq : i+1=a
      · rw [if_pos eq,show i=a-1 by omega,border h]
        simp
      rw [if_neg eq]
    have d (i : Int) (hi : i ≤ a-↑(t+1:Nat)) : run r (t+1) i = run q (t+1) i := by
      rw [Nat.add_comm,run_add,run_add]
      exact light_cone (fun j _ up => same j (by omega))
    rw [marked,if_neg (by omega),← at_true g,readAt,readAt,d _ (by omega),d _ (by omega)]

end Rule30.Diagonal.Packets
