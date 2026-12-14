import Rule30.Quad.FunnelMachine
import Rule30.CompassArchive

/-!
A complete prior word has a fixed address depending only on its age.
The proof also allows a separate experiment in which either the chosen
source or the record can be replaced on any subset of rounds. None of
these replacements reaches the high suffix carrying older words.
-/
namespace Rule30.Quad.Funnel.Memory
open Compact (Suffix Last)
open Shuttle (delay)
open Radial (put protects)
open Rotor.Front (evolve evolve_add)
open Rotor.Front.Pair.Compass.Port.Wake.Archive (shift_run restore restore_eq top_run)

def growth (n d : Nat) := 206+162*n+9*d

theorem span (n d : Nat) : period n d=d+growth n d := by
  rw [clock];unfold growth;omega

/-- Only 'ordinary' has no intervention. -/
inductive Test where
  | ordinary
  | source (b : Bool)
  | record (b : Bool)

def trial (x : Row) (j : Int) (n d : Nat) : Test → Row
  | .ordinary => run x (period n d)
  | .source b => run (writeSource (run x (access n d)) (slot j n d) b) (5+delay n)
  | .record b => run (put (run x (record n d)) (slot j n d) b) (delay n)

def output (x : Row) (j : Int) (n d : Nat) : Test → Bool
  | .ordinary => answer x j n d
  | .source b => b
  | .record b => b

variable {x y : Row} {j : Int} {n d a : Nat}

theorem trial_ok (h : Ready x j n d) (o : Test) :
    let y := trial x j n d o
    Ready y (j+↑d) n d ∧ y (j+↑d+1)=output x j n d o ∧
      ∀ i>j+↑(period n d), y i=run x (period n d) i := by
  cases o with
  | ordinary => exact ⟨h.next.1,h.next.2,fun _ _ => rfl⟩
  | source b =>
    obtain ⟨r,t⟩ := h.live.2.2.2.2 b
    refine ⟨r.reset,r.home,?_⟩
    intro i hi
    rw [trial,show period n d=access n d+(5+delay n) by unfold period record;omega,run_add x]
    apply t
    unfold period record access arrival hops at hi
    unfold source slot Shuttle.mark
    split <;> omega
  | record b =>
    obtain ⟨r,u,_,_,_,t⟩ := h.write.1.edit b
    refine ⟨r,u,?_⟩
    intro i hi
    rw [trial,period,run_add]
    apply t
    unfold period record access arrival hops at hi
    unfold slot Shuttle.mark
    omega

private theorem same (a t : Nat) : Packet.evolve a t=evolve a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [Packet.evolve,ih,evolve];rfl

theorem high (s : Suffix x (j+1) a)
    (u : ∀ i>j+↑(period n d), y i=run x (period n d) i) :
    Suffix y (j+↑d+1+↑(growth n d)) (evolve a (period n d)) := by
  intro i
  rw [←same,s.after,u]
  · rw [span];congr 1;omega
  rw [span];omega

def session (n d a : Nat) (f : Nat → Test) : Nat → Row
  | 0 => seed n d a
  | k+1 => trial (session n d a f k) (origin 0 d k) n d (f k)

/-- Keep all the high rays and append the physical low block. -/
def data (n d a : Nat) (f : Nat → Test) : Nat → Nat
  | 0 => a
  | k+1 =>
    let head := Center.Reverse.word (session n d a f (k+1)) (origin 0 d (k+1)+1) (growth n d)
    Plan.Packed.join 1 (growth n d) head (evolve (data n d a f k) (period n d))

theorem next (d k : Nat) : origin 0 d (k+1)=origin 0 d k+↑d := by
  rw [origin,origin,Nat.succ_mul];omega

theorem state (n d a : Nat) (f : Nat → Test) (k : Nat) :
    Ready (session n d a f k) (origin 0 d k) n d ∧
    Suffix (session n d a f k) (origin 0 d k+1) (data n d a f k) := by
  induction k with
  | zero => simpa [session,data,origin] using And.intro (prepared n d a) (initial n d a)
  | succ k ih =>
    obtain ⟨h,_,e⟩ := trial_ok ih.1 (f k)
    rw [data,next]
    refine ⟨h,(high ih.2 e).prepend ?_⟩
    exact fun _ hi => Center.word_bit _ _ hi

theorem issued (n d a : Nat) (f : Nat → Test) (k : Nat) :
    (data n d a f (k+1)).testBit 0=
      output (session n d a f k) (origin 0 d k) n d (f k) := by
  rw [(state n d a f (k+1)).2,next,Int.natCast_zero,Int.add_zero,session]
  exact (trial_ok (state n d a f k).1 (f k)).2.1

theorem skip (n d a : Nat) (f : Nat → Test) (k : Nat) :
    data n d a f (k+1) >>> growth n d=evolve (data n d a f k) (period n d) := by
  have g := state n d a f k
  have u := high g.2 (trial_ok g.1 (f k)).2.2
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,(state _ _ _ _ _).2,next,session,u]
  congr 1
  omega

theorem suffix (n d a : Nat) (f : Nat → Test) (k age : Nat) :
    data n d a f (k+age) >>> (age*growth n d)=evolve (data n d a f k) (age*period n d) := by
  induction age with
  | zero => simp [evolve]
  | succ age ih =>
    rw [←Nat.add_assoc,Nat.succ_mul, Nat.add_comm (age*growth n d),
      Nat.shiftRight_add,skip,shift_run,ih,←evolve_add,Nat.succ_mul]

/-- An external decoder. Physical return to the controller is
    proved for the newest selector, not for arbitrary ages. -/
def read (n d age z : Nat) := restore (age*period n d) (z >>> (age*growth n d))

theorem recover (n d a : Nat) (f : Nat → Test) (k age : Nat) :
    read n d age (data n d a f (k+age))=data n d a f k := by
  rw [read,suffix,restore_eq]

theorem retained (n d a : Nat) (f : Nat → Test) (k age : Nat) :
    (read n d age (data n d a f (k+1+age))).testBit 0=
      output (session n d a f k) (origin 0 d k) n d (f k) := by
  rw [recover,issued]

theorem grows {m : Nat} (h : Last a m) (n d : Nat) (f : Nat → Test) (k : Nat) :
    Last (data n d a f k) (m+k*growth n d) := by
  have e := suffix n d a f 0 k
  rw [Nat.zero_add,data] at e
  have u := top_run (show Watched.Top a m from h) (k*period n d)
  rw [←e] at u
  constructor
  · have t := u.1
    rw [Nat.testBit_shiftRight,Nat.add_comm] at t
    exact t
  intro i hi
  have t := u.2 (i-k*growth n d) (by omega)
  rwa [Nat.testBit_shiftRight,show k*growth n d+(i-k*growth n d)=i by omega] at t

theorem unedited (n d a k : Nat) :
    session n d a (fun _ => .ordinary) k=epoch (seed n d a) n d k := by
  induction k with
  | zero => simp [session,epoch,run]
  | succ k ih => rw [session,trial,ih,epoch,epoch,Nat.succ_mul,run_add]

theorem actual (n d a k : Nat) :
    data n d a (fun _ => .ordinary) k=history n d a k := by
  have s := (state n d a (fun _ => .ordinary) k).2
  rw [unedited] at s
  apply Nat.eq_of_testBit_eq
  intro i
  rw [s,replay]

theorem archive (n d a k age : Nat) :
    read n d age (history n d a (k+age))=history n d a k := by
  rw [←actual,←actual,recover]

theorem past (n d a k age : Nat) :
    (read n d age (history n d a (k+1+age))).testBit 0=
      result (seed n d a) 0 n d k := by
  rw [archive,replay,Int.natCast_zero,Int.add_zero]
  exact ((prepared n d a).continues k).2.2.2.2.1

theorem injective {b : Nat} (n d k : Nat)
    (e : history n d a k=history n d b k) : a=b := by
  have u := archive n d a 0 k
  have v := archive n d b 0 k
  rw [Nat.zero_add,e] at u
  rw [Nat.zero_add] at v
  exact u.symm.trans v

theorem unbounded {m : Nat} (h : Last a m) (n d k : Nat) :
    Last (history n d a k) (m+k*growth n d) := by
  rw [←actual]
  exact grows h _ _ _ _

end Rule30.Quad.Funnel.Memory
