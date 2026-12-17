import Rule30.BobbinLoopFixed

/-!
All prior physical Y emissions from the live input are recoverable
at each stationary return. This is a one-row code. No past samples,
initial bits or external queue are arguments of the reader.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Holly.Home (period)
open Quad.Command.BobbinStation.Flight (Blank)
open Orbit (Last)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 650000

def elapsed (k : Nat) := 1+period*k
def sample (k : Nat) := run (initial false) (elapsed k)
def stamp (i : Nat) := period*i+304
def issue (i : Nat) := Orbit.printout (run (initial false) (stamp i))
def endSite (k : Nat) : Int := 133559+↑(elapsed k)
def index (e : Int) := (e-133560).toNat/69537
def lag (k i : Nat) := elapsed k-stamp i
def location (k i : Nat) : Int := 2426+↑(lag k i)
def ticket (z : Row) (k i : Nat) := Orbit.printout
  (Quad.Command.BobbinStation.Flight.launch z (endSite k) (lag k i))
def records (z : Row) (k : Nat) : Nat → Word
  | 0 => []
  | i+1 => records z k i++(if ticket z k i=Y then ticket z k i else [])

variable {k i : Nat} {x : Row}

theorem marked (i : Nat) : issue i=Y ↔ i%3=1 := by
  have e : issue i=Orbit.issue (Orbit.row false) (i+1) := by
    rw [issue,firstRow,←run_add,Orbit.issue]
    rw [show 69538+stamp i=Orbit.stamp (i+1)+305 by unfold stamp Orbit.stamp period;omega]
  rw [e,(Orbit.returning _).2]
  omega

theorem edge : Last (initial false) 133559 := by
  rw [firstRow]
  exact Orbit.edge.after 69538

theorem measured (k : Nat) : Last (sample k) (endSite k) := edge.after (elapsed k)

theorem count (k : Nat) : index (endSite k)=k := by
  unfold index endSite elapsed period;omega

theorem place (l : i<k) :
    lag k i=69537*(k-i)-303 ∧ 70000<location k i ∧ location k i+4<endSite k := by
  unfold location endSite lag elapsed stamp period
  omega

theorem recovered (l : i<k) : ticket (sample k) k i=issue i := by
  have e : elapsed k=stamp i+lag k i := by unfold lag elapsed stamp period;omega
  have g := Orbit.inverse (edge.2.later (stamp i)) (lag k i)
  rw [←run_add,←e,Int.add_assoc,←Int.natCast_add,←e] at g
  unfold ticket endSite sample issue
  rw [g]

theorem localTicket (l : i<k) (g : Blank x (endSite k))
    (e : ∀ j : Int, location k i≤j → x j=sample k j) :
    ticket x k i=issue i := by
  have u := Orbit.localCode (j:=2426) (d:=lag k i) g (measured k).2 e
  rw [←recovered l,ticket,ticket,Orbit.printout,Orbit.printout]
  rw [u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide),u _ (by decide)]

theorem population (g : ∀ i<k,ticket x k i=issue i) (l : i≤k) :
    records x k i=copies Y ((i+1)/3) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [records,ih (by omega),g i (by omega)]
    by_cases e : i%3=1
    · rw [if_pos ((marked i).mpr e),(marked i).mpr e,
        show (i+1+1)/3=(i+1)/3+1 by omega,copies.back]
    rw [if_neg (fun h => e ((marked i).mp h)),List.append_nil,
      show (i+1+1)/3=(i+1)/3 by omega]

theorem older (e : ∀ j : Int, 70000<j → x j=sample k j) :
    Last x (endSite k) ∧ records x k k=copies Y ((k+1)/3) := by
  have l : 70000<endSite k := by unfold endSite;omega
  have h : Last x (endSite k) := ⟨(e _ l).trans (measured k).1,
    fun _ u => (e _ (by omega)).trans ((measured _).2 _ u)⟩
  exact ⟨h,population (fun _ a =>
    localTicket a h.2 (fun _ b => e _ (by have := (place a).2.1;omega))) (Nat.le_refl _)⟩

end Rule30.ForwardLoom.Bobbin.Loop
