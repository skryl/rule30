import Rule30.CompassQueueFilterThree
import Rule30.CompassQueueFilterMark
import Rule30.Quad.Suffix

/-!
Convert a right-frame return to a finite obstruction for a receiver at
a literal site. Only the observed finite word is needed. In particular
no experiment has to wait for a tag step.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter
open Plan.Packed (update)
open Packet (evolve)
open Quad.Compact (Suffix)
open Ruler (frame)
open Pulse (Word)
open CTS (Program)

def line (x j : Nat) : Nat → Word
  | 0 => []
  | k+1 => x.testBit j :: line (update 1 x) (j-1) k

theorem line_length (x j n : Nat) : (line x j n).length=n := by
  induction n generalizing x j with
  | zero => rfl
  | succ n ih => simp [line,ih]

def column (x : Row) (i : Int) (t : Nat) := run x t i

theorem line_read {x : Row} {a : Int} {u : Nat} (h : Suffix x a u)
    (j n : Nat) (len : n≤j+1) :
    slice (column x (a+j)) 0 n = line u j n := by
  suffices ∀ (t k : Nat) (v : Nat), k≤j+1-t →
      Suffix (run x t) (a+t) v →
      slice (column x (a+j)) t k = line v (j-t) k from
    by simpa using this 0 n u len (by simpa [run] using h)
  intro t k
  induction k generalizing t with
  | zero => intros; rfl
  | succ k ih =>
    intro v fit hv
    have first : column x (a+j) t = v.testBit (j-t) := by
      rw [hv,show a+↑t+↑(j-t)=a+j by omega];rfl
    have advance : Suffix (run x (t+1)) (a+↑(t+1)) (update 1 v) := by
      have e := hv.after 1
      rw [←run_add,show a+↑t+↑(1:Nat)=a+↑(t+1) by omega] at e
      exact e
    rw [slice,line,first,ih _ _ (by omega) advance,show j-(t+1)=j-t-1 by omega]

theorem after {x : Row} {a : Int} {u : Nat} (h : Suffix x a u) (d : Nat) :
    Suffix (frame x d) a (evolve u d) := by
  intro r
  rw [h.after d,Ruler.frame,show a+↑d+↑r=a+↑r+↑d by omega]

theorem recur {x : Row} {a : Int} {u d : Nat} (h : Suffix x a u)
    (ret : evolve u d=u) (k : Nat) :
    Suffix (frame x (d*k)) a u := by
  induction k with
  | zero => simpa [Ruler.origin] using h
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add]
    simpa only [ret] using after ih d

theorem aligned {p : Program} {a : Int} {u d n : Nat}
    (h : Suffix (panel p).e.seed a u) (ret : evolve u d=u) {w : Word}
    (eq : ∃ k, stamp p w = d*k+n) :
    Suffix ((code p).row w) a (evolve u n) := by
  obtain ⟨k,e⟩ := eq
  rw [encoded,prepared,e,Ruler.add]
  exact after (recur h ret k) n

/-- A mixed pair with one common observed word sufficient to rule
out every deterministic monitor on three memory states. -/
theorem pair {p : Program} {a : Int} {u : Nat} {P : Word → Prop} {w v : Word}
    (hit : P w) (miss : ¬P v)
    (x : Suffix ((code p).row w) a u) (y : Suffix ((code p).row v) a u)
    (j n : Nat) (len : n≤j+1) (block : Three.common [line u j n]=0) (m : Three.M) :
    ¬m.Exact P (fun z => column ((code p).row z) (a+j)) := by
  apply Three.impossible _ _ block
  intro b hb
  rw [List.mem_singleton.mp hb]
  refine ⟨column ((code p).row w) (a+j),0,?_,?_⟩
  · rw [line_length,Nat.zero_add]
    refine ⟨⟨w,hit,fun _ _ => rfl⟩,⟨v,miss,?_⟩⟩
    intro r hr
    apply light_cone
    intro i lo _
    have loc : a+↑(i-a).toNat=i := by omega
    rw [←loc,←y,←x]
  rw [line_length]
  exact line_read x _ _ len

theorem fixed {p : Program} {a : Int} {u d : Nat}
    (h : Suffix (panel p).e.seed a u) (ret : evolve u d=u) (clock : d∣(panel p).P)
    (w : Word) : Suffix ((code p).row w) a (update 1 u) := by
  apply aligned (n:=1) h ret
  obtain ⟨k,e⟩ := clock
  exact ⟨k*launch 0 w,by rw [stamp,e,Nat.mul_assoc]⟩

/-- A program-dependent check needing no special input pair. All
compiled inputs have the same readings over this finite interval. -/
theorem blocked {p : Plan.Target} {a : Int} {u d : Nat}
    (h : Suffix (panel p.prog).e.seed a u) (ret : evolve u d=u) (clock : d∣(panel p.prog).P)
    (j n : Nat) (len : n≤j+1) (block : Three.common [line (update 1 u) j n]=0)
    (m : Three.M) :
    ¬m.Exact (Mark p) (fun z => column ((code p.prog).row z) (a+j)) := by
  obtain ⟨v,hit⟩ := can_mark p []
  exact pair hit (zero_quiet p 0) (fixed h ret clock _) (fixed h ret clock _) j n len block m

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter
