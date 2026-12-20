import Rule30.BobbinRelayTrigger
import Rule30.HiddenTileHollySerialCode

/-!
A finite N/C program can release its last four-slot result onto
Holly's period-101 background. The short detector then applies at
every tick, including the overlap with the final launch and every
tick after the program. This is the stationary ring analogue of
HiddenTileHollySerialDetect.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Finite
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Fir (view)
open Rotor.Front.Pair.Compass (bit stock)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def control : Word → Row
  | [] => Launch low
  | b::s => circuit b (control s)
def Loaded (x : Row) (s : Word) (i : Value) := Packet x (control s) i
def read : Word → Value → Nat → Value
  | [],i,_ => i
  | _::_,i,0 => i
  | b::s,i,k+1 => read s (Station.next b i) k

variable {x : Row} {i : Value} {b : Bool} {s : Word} {k t n : Nat}

theorem zero (s : Word) (i : Value) : read s i 0=i := by cases s <;> rfl

theorem Loaded.after (g : Loaded x s i) (l : k≤s.length) :
    Loaded (orbit x k) (s.drop k) (read s i k) := by
  induction k generalizing x s i with
  | zero => rw [zero,List.drop_zero];exact g
  | succ k ih =>
    cases s with
    | nil => simp at l
    | cons b s =>
      have a : Round x i b (control s) := g
      have h := ih (s:=s) (i:=Station.next b i) (x:=run x period) a.returns (by simpa using l)
      rw [orbit,Nat.mul_succ,Nat.add_comm,run_add,List.drop_succ_cons,read]
      exact h

theorem Loaded.blank (g : Loaded x s i) : run x 902 sensor=false := by
  cases s with
  | nil => exact Serial.Loaded.blank (ms:=[]) (i:=i) g
  | cons b s => exact Round.blank (o:=b) (y:=control s) (i:=i) g

theorem Loaded.beat (g : Loaded x s i) (u : Nat) (l : u≤52117 ∨ s=[]) :
    run x (965+u) sensor=Home.beat (label i) u := by
  cases s with
  | nil => exact Serial.Loaded.beat (ms:=[]) (i:=i) g _ (.inr rfl)
  | cons b s =>
    have h : Round x i b (control s) := g
    have a := h.signal.free.hears (t:=u) (by
      rcases l with l|l
      · unfold rail;omega
      contradiction)
    rw [Home.start,HiddenTile.Fir.view_run,view,←run_add] at a
    exact a

theorem Loaded.hears (g : Loaded x s i) (l : k≤s.length) (u : Nat)
    (m : u≤52117 ∨ k=s.length) :
    run x (anchor k+u) sensor=Home.beat (label (read s i k)) u := by
  have a := (g.after l).beat u (m.imp_right fun h => by rw [h,List.drop_length])
  rw [orbit,←run_add,←Nat.add_assoc] at a
  exact a

theorem Loaded.shows (g : Loaded x s 4) : detector.fires (run x 965) := by
  cases s with
  | nil => exact Serial.Loaded.shows (ms:=[]) g
  | cons b s => exact Round.shows (o:=b) (y:=control s) g

theorem Loaded.excluded (g : Loaded x s i) (l : k≤s.length) (h : found x t)
    (a : t<anchor k) (d : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (read s i k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears l _ (Or.inl (by omega))]
  intro r
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,run_add]
  exact (g.after l).blank

theorem Loaded.vertical (g : Loaded x s i) (t : Nat) :
    found x t ↔ ∃k,k≤s.length ∧ t=anchor k ∧ read s i k=4 := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded (k:=0) (by omega) h (by unfold anchor;omega) (by unfold anchor;omega)
    let k := min ((t-965)/period) s.length
    have a : k≤s.length ∧ anchor k≤t ∧ (k<s.length → t<anchor (k+1)) := by
      unfold k anchor period;omega
    have d : t≤anchor k+51791 ∨ k=s.length := by
      apply Decidable.byContradiction
      intro q
      have u := a.2.2 (by omega)
      exact g.excluded (by omega) h u (by unfold anchor period at *;omega)
    have w := sync (label (read s i k)) (t-anchor k) (by
      intro j
      rw [←g.hears a.1 _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.2.1]
      exact h _ (by omega))
    exact ⟨k,a.1,by omega,Home.distinct _ _ w.2⟩
  rintro ⟨k,q,rfl,e⟩
  intro j l
  rw [g.hears q _ (Or.inl (by omega)),e]
  rfl

theorem Loaded.spatial (g : Loaded x s i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,k≤s.length ∧ t=anchor k ∧ read s i k=4 := by
  constructor
  · exact fun h => (g.vertical t).mp (confirmed h)
  rintro ⟨k,q,rfl,e⟩
  have h := g.after q
  rw [e] at h
  rw [anchor,run_add]
  exact h.shows

theorem Loaded.pulse (g : Loaded x s i) (l : k≤s.length) :
    run x (mark k) sensor=decide (read s i k≠4) := by
  rw [show mark k=anchor k+326 by unfold anchor mark;omega,g.hears l _ (Or.inl (by decide))]
  exact (by decide : ∀u : Value,Home.beat (label u) 326=decide (u≠4)) _

theorem early (g : Loaded (run x n) s i) (l : n≤16780) (a : t<n) :
    ¬found x t := by
  intro h
  let d := n+965-t
  have e : t+d=n+965 := by unfold d;omega
  apply conflict (label i) (d:=d) (by unfold d;omega)
  · intro j
    rw [←h _ (by unfold d;omega),←Nat.add_assoc,e,Nat.add_assoc,run_add,g.beat _ (.inl (by omega))]
  intro _
  rw [←h _ (by unfold d;omega),show t+(d-63)=n+902 by unfold d;omega,run_add]
  exact g.blank

def Report (s : Word) (i : Value) (n t : Nat) :=
  ∃k,k≤s.length ∧ t=n+anchor k ∧ read s i k=4

theorem observe (g : Loaded (run x n) s i) (l : n≤16780) (t : Nat) :
    (found x t ↔ Report s i n t) ∧ (detector.fires (run x t) ↔ Report s i n t) := by
  by_cases a : t<n
  · have u := early g l a
    have v : ¬Report s i n t := by rintro ⟨k,_,e,_⟩;omega
    exact ⟨iff_of_false u v,iff_of_false (fun z => u (confirmed z)) v⟩
  have h := g.vertical (t-n)
  have f := g.spatial (t-n)
  rw [show found (run x n) (t-n) ↔ found x t by
    simp only [found,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (show n≤t by omega)]] at h
  rw [←run_add,Nat.add_sub_of_le (by omega)] at f
  rw [h,f,and_self]
  exact exists_congr fun k => and_congr_right fun _ => and_congr_left fun _ => by omega

theorem outside (g : Loaded (run x n) s i) (k : Nat) :
    x (Serial.left (n+anchor s.length)-1-↑k)=bit (-↑k) := by
  apply Serial.outside
  have h := g.after (Nat.le_refl s.length)
  rw [List.drop_length] at h
  intro j l
  have z := Serial.Loaded.final (ms:=[]) (i:=read s i s.length) h j l
  rw [orbit,←run_add,←run_add,List.length_nil,show n+(period*s.length+anchor 0)=n+anchor s.length by unfold anchor;omega] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Finite
