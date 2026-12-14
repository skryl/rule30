import Rule30.QuickLibraryPulseDeckAlarm
import Rule30.QuickLibraryAlarm

/-!
Every finite stream of pairs and probes can have the same alternating
left exterior. Each new record needs at most 624 prepared sites.
After the final card the alternating wall is permanent and prevents
any spurious future report.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck.Cap
open Packet
open Watched.Control (Rail Pair)
open Carrier (Stable alt)

variable {s : Script} {n k m w : Nat} {p : Rail} {b : Bool}

private theorem pairs_eq (p : Rail) (q : Pair) (i : Nat) :
    Watched.Control.pairs p q i=Decade.pairs p q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Watched.Control.pairs,Decade.pairs,ih];rfl

private theorem steady (h : Stable p n) (q : Pair) : Stable (pull p q) (n+5) := by
  intro j
  rw [pull,pairs_eq,show j+(n+5)+1=j+(n+6) by omega]
  exact h.pulled q j

private theorem wind (h : Stable p n) (c : Card) (m : Nat) :
    Stable (c.wind p m) (n+5*m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Card.wind,show n+5*(m+1)=n+5*m+5 by omega]
    exact steady ih _

private theorem emit (h : Stable p n) (c : Card) : Stable (c.emit p) (n+624) := by
  intro j
  rw [Card.emit,if_neg (by omega),show j+(n+624)-104=j+(n+5*104) by omega]
  exact wind h c 104 j

def rail (s : Script) (k : Nat) : Nat → Rail
  | 0 => alt
  | n+1 => (s k).emit (rail s (k+1) n)

def start (s : Script) (n w : Nat) := seed (rail s 0 n) w

theorem fixed (s : Script) (n k : Nat) : Stable (rail s k n) (624*n) := by
  induction n generalizing k with
  | zero => intro j;rfl
  | succ n ih => rw [rail,Nat.mul_succ];exact emit (ih _) _

theorem exterior (s : Script) (n w j : Nat) :
    start s n w (-1-↑(j+624*n:Nat))=decide (j%2=0) := by
  exact (seed_left (rail s 0 n) w (j+624*n)).trans (fixed s n 0 j)

theorem orbit (s : Script) (h : Reg b w) (le : k≤n) :
    run (start s n w) (104*k)=seed (rail s k (n-k)) (word s w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih (by omega),show n-k=n-(k+1)+1 by omega,rail,word]
    exact Ready.execute ⟨h.repeated s k,seed_left _ _,seed_data _ _⟩

theorem running (s : Script) (h : Reg b w) (lt : k<n) :
    Ready (run (start s n w) (104*k)) (s k) (rail s (k+1) (n-(k+1)))
      (control s w k) (word s w k) := by
  rw [orbit s h (Nat.le_of_lt lt),show n-k=n-(k+1)+1 by omega,rail]
  exact ⟨h.repeated s k,seed_left _ _,seed_data _ _⟩

def rest (b : Bool) := Plan.Packed.join 1 104 0xaaaaaaaaaaaaaaaaaaaaaaaaaa (tag b)

private theorem end_header (h : Reg b w) : Has (seed alt w) (-104) 117 (rest b) := by
  intro i hi
  by_cases low : i<104
  · have a : (rest b).testBit i=(0xaaaaaaaaaaaaaaaaaaaaaaaaaa:Nat).testBit i := by
      simpa [Plan.Packed.bit,rest] using
        (Plan.Packed.join_left (L:=1) (x:=0xaaaaaaaaaaaaaaaaaaaaaaaaaa) (y:=tag b)
          (j:=0) (by decide) low)
    rw [a,seed,if_pos (by omega),show (-1-(-104+↑i:Int)).toNat=103-i by omega]
    exact (show ∀ j : Fin 104, (0xaaaaaaaaaaaaaaaaaaaaaaaaaa:Nat).testBit j.val=alt (103-j.val)
      by decide +kernel) ⟨i,low⟩
  have a : (rest b).testBit i=(tag b).testBit (i-104) := by
    simpa [Plan.Packed.bit,rest] using
      (Plan.Packed.join_right (L:=1) (x:=0xaaaaaaaaaaaaaaaaaaaaaaaaaa) (y:=tag b)
        (j:=0) (i:=i) (n:=104) (by omega))
  rw [a,←show w%2^13=tag b from h,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
    seed,if_neg (by omega),show (-104+↑i:Int).toNat=i-104 by omega]

private theorem stay (w t : Nat) : Left (run (seed alt w) t) 0 alt := by
  induction t with
  | zero => exact seed_left _ _
  | succ t ih =>
    intro i
    rw [run,step,show (0:Int)-1-↑i-1=0-1-↑(i+1:Nat) by omega,ih,ih]
    cases i with
    | zero => rfl
    | succ i =>
      rw [show (0:Int)-1-↑(i+1:Nat)+1=0-1-↑i by omega,ih]
      by_cases e : i%2=0
      · simp [localRule,alt,e,show (i+1)%2=1 by omega,show (i+1+1)%2=0 by omega]
      simp [localRule,alt,e,show (i+1)%2=0 by omega,show (i+1+1)%2=1 by omega]

theorem finished (w t : Nat) : ¬alarm.fires (run (seed alt w) t) := by
  intro e
  have d := alarm_iff.mp e 0 (by decide)
  have v : mark.testBit 0=true := by decide +kernel
  exact (show true≠false by decide) (v.symm.trans (d.trans (stay w t 103)))

set_option maxHeartbeats 2000000 in
private theorem safe (b : Bool) : ∀ r : Fin 51, overlap (r.val+1) mark (rest b)=false := by
  cases b <;> decide +kernel

theorem exact_time (s : Script) (h : Reg b w) (n t : Nat) :
    alarm.fires (run (start s n w) t) ↔
      t/104<n ∧ t%104=0 ∧ s (t/104)=.probe ∧ control s w (t/104)=true := by
  by_cases lt : t/104<n
  · have a := running s h lt
    by_cases e : t%104=0
    · have r := a.report
      rw [show 104*(t/104)=t by omega] at r
      rw [r]
      simp only [lt,e,true_and]
    have quiet : ¬alarm.fires (run (run (start s n w) (104*(t/104))) (t%104)) := by
      by_cases last : t/104+1=n
      · have eq := orbit s h (Nat.le_refl n)
        rw [show n-n=0 by omega,rail] at eq
        have same : run (run (start s n w) (104*(t/104))) 104=seed alt (word s w n) := by
          rw [←run_add,show 104*(t/104)+104=104*n by omega,eq]
        have a' := end_header (h.repeated s n)
        rw [←same] at a'
        exact a.between a' (safe _) (by omega) (by omega)
      have v := running s h (k:=t/104+1) (n:=n) (by omega)
      rw [Nat.mul_succ,run_add] at v
      exact a.quiet v (by omega) (by omega)
    rw [←run_add,show 104*(t/104)+t%104=t by omega] at quiet
    simp [quiet,e]
  have eq := orbit s h (Nat.le_refl n)
  rw [Nat.sub_self,rail] at eq
  have quiet := finished (word s w n) (t-104*n)
  rw [←eq,←run_add,show 104*n+(t-104*n)=t by omega] at quiet
  simp [quiet,lt]

end Rule30.Quick.Seven.Library.Pulse.Deck.Cap
