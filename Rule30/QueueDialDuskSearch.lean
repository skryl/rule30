import Rule30.QueueDialDuskSignal

/-! The same public trajectory reads the mask at the following boundary. Two of every three head decisions finish before that reading. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)
local notation "lag" => Penta.Path.lag
def marker (x : Nat → Bool) (t : Nat) := x (B (lag t+1)) ^^ sky (-↑(lag t+1:Nat))
def bitAt (x : Nat → Bool) (t h : Nat) := early x t h==sky (-↑(lag t))
def answer (x : Nat → Bool) (t h j : Nat) :=
  if j=2 then bitAt x t h ^^ marker x t else bitAt x t h
def test (x : Nat → Bool) (t h j k : Nat) (b : Bool) :=
  (∀j<k,same x (next t j) h) ∧ ¬same x (next t k) h ∧ b=answer x (next t k) h j

variable (p : CTS.Program) (w : Word) (n : Nat)
def skips := target w n-entry w n

theorem blockIndex (d : Nat) (l : n<d) : lag (mark p w n d)=pad p w+d := by
  have g := inside p w n d l
  rw [block,←Nat.add_assoc] at g
  apply Penta.Path.focus _ (Nat.lt_of_le_of_lt (Nat.le_add_right ..) g)
  exact Nat.le_add_right ..

theorem carry (d : Nat) (l : n<d) : hop (mark p w n d)=mark p w n (d+1) := by
  have f := Glide.grows (pad p w) d
  rw [hop,blockIndex _ _ _ _ l,delay,block,block,Nat.zero_add,Nat.zero_add,mark,mark]
  unfold block at *
  rw [←Nat.add_assoc (pad p w) d 1] at *
  omega

theorem along (k : Nat) : next (stamp p w n) k=mark p w n (entry w n+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := deep w n
    rw [Glide.next,ih,carry _ _ _ _ (by omega),Nat.add_assoc]

theorem prior (k : Nat) (l : k<skips w n) :
    same (stream p w) (next (stamp p w n) k) (front w n) := by
  have g := deep w n
  unfold skips at l
  rw [along];exact clear p w n _ (by omega) (by omega)

theorem arrived : next (stamp p w n) (skips w n)=mark p w n (target w n) := by
  rw [along,skips,Nat.add_sub_of_le (ahead w n)]

theorem reference (d : Nat) : sky (-↑(pad p w+d))=sky (-↑d) := by
  unfold sky
  congr 1;apply Fin.ext;simp only [phase,pad];omega

theorem polarity (d : Nat) (l : n<d) : sky (-↑(lag (mark p w n d)))=sky (-↑d) := by
  rw [blockIndex p w n d l,reference]

theorem identified (b : Bool) (v : Word) (y : flow p w n=b::v) :
    bitAt (stream p w) (next (stamp p w n) (skips w n)) (front w n)=report (mask w) n b := by
  rw [bitAt,arrived,polarity p w n _ (Nat.lt_of_lt_of_le (deep ..) (ahead ..)),raw p w n b v y]

theorem restores :
    marker (stream p w) (next (stamp p w n) (skips w n))=mask w := by
  have l := Nat.lt_of_lt_of_le (deep w n) (ahead w n)
  have g : (-↑(target w n+1:Nat):Int)+68<0 := by
    have := left w n;have := key w n;omega
  have e := replay p w (target w n+1) 0 (by simpa using Glide.grows (pad p w) (target w n+1))
  rw [Nat.add_zero,Nat.add_zero (offset w),root,bias w _ g] at e
  rw [marker,arrived,blockIndex _ _ _ _ l,Nat.add_assoc,reference,←block,e]
  cases sky (-↑(target w n+1:Nat)) <;> cases mask w <;> rfl

theorem room (k : Nat) :
    let t := next (stamp p w n) k
    t+front w n*6<B (lag t+1) ∧ B (lag t+1)<hop t := by
  intro t
  have l : n<entry w n+k := Nat.lt_of_lt_of_le (deep ..) (Nat.le_add_right ..)
  have g : 0<age p w n :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.zero_lt_succ _)
  unfold t
  rw [along,blockIndex _ _ _ _ l,Nat.add_assoc,carry _ _ _ _ l,←block]
  exact ⟨inside _ _ _ _ l,Nat.lt_add_of_pos_right g⟩


theorem read (b : Bool) (v : Word) (y : flow p w n=b::v) :
    answer (stream p w) (next (stamp p w n) (skips w n)) (front w n) (n%3)=b := by
  rw [answer,identified p w n b v y,restores]
  split
  · rename_i h;rw [report,part,if_pos h]
    cases mask w <;> cases b <;> rfl
  exact actual _ _ _ (by assumption)

theorem found (b : Bool) (v : Word) (y : flow p w n=b::v) (k : Nat) (c : Bool) :
    test (stream p w) (stamp p w n) (front w n) (n%3) k c ↔ k=skips w n ∧ c=b := by
  have z : ¬same (stream p w) (next (stamp p w n) (skips w n)) (front w n) := by
    rw [arrived];exact crossed p w n
  constructor
  · rintro ⟨h,l,a⟩
    rcases Nat.lt_trichotomy k (skips w n) with s|s|s
    · exact False.elim (l (prior p w n _ s))
    · rw [s,read p w n b v y] at a;exact ⟨s,a⟩
    exact False.elim (z (h _ s))
  rintro ⟨rfl,rfl⟩
  exact ⟨prior p w n,z,(read p w n c v y).symm⟩



end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
