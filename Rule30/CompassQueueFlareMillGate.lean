import Rule30.CompassQueueFlareMillBarrier

/-!
A twenty-bit patch, with two independently editable operands, launches
the same release on either mismatch. In both matching cases a shifted
shield closes forever. Nothing east of the twenty bits is constrained.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Gate
open Center.Reverse (word)
open Packet (Has evolve)
set_option Elab.async false

def value (a b : Bool) := 0x902+8*(!a).toNat+128*b.toNat
def Fits (x : Row) (n : Nat) (a b : Bool) :=
  Base x (site n+6) 53 ∧ Has x (site n+6) 20 (value a b)
def packed (a b : Bool) := 0xe0e6e65+2^28*value a b
def date (n : Nat) := 39+26*n
def result (n : Nat) := site n+11

variable {x : Row} {n : Nat} {a b : Bool}

theorem Fits.packet (h : Fits x n a b) : Has x (site n-22) 48 (packed a b) := by
  have l : ∀ a b : Bool, ∀ i : Fin 28,
      (packed a b).testBit i.val=bit (25+↑i.val) := by decide +kernel
  have r : ∀ a b : Bool, ∀ i : Fin 20,
      (packed a b).testBit (i.val+28)=(value a b).testBit i.val := by decide +kernel
  intro j e
  by_cases u : j<28
  · rw [h.1 _ (by omega),show 53+(site n-22+↑j-(site n+6))=25+↑j by omega]
    exact l a b ⟨j,u⟩
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=i+28 := ⟨j-28,by omega⟩
  rw [show site n-22+↑(i+28:Nat)=site n+6+↑i by omega,←h.2 _ (by omega)]
  exact r a b ⟨i,by omega⟩

theorem Fits.raw (h : Fits x n a b) : run x 2 (result n)=(!(a ^^ b)) := by
  have g := (h.packet.after 2 (m:=44) (by decide)) 31 (by decide)
  rw [show site n-22+↑(2:Nat)+↑(31:Nat)=result n by unfold result;omega] at g
  rw [←g]
  cases a <;> cases b <;> decide +kernel

theorem Fits.armed (h : Fits x n a b) : Armed x (site n) := by
  constructor
  · intro i l
    rw [h.1 _ (by omega)];congr 1;omega
  rw [Cut.chip h.packet (r:=22) (by omega) (by decide)]
  cases a <;> cases b <;> decide +kernel

theorem Fits.onset (h : Fits x n a b) (e : a≠b) : Flare.onset x (site n) 2 := by
  constructor
  · change word (run x 22) (site n) 4≠8
    rw [Cut.chip (h.packet.after 22 (m:=4) (by decide)) (r:=0) (by omega) (by decide)]
    cases a <;> cases b <;> first | contradiction | decide +kernel
  intro j l u
  apply u
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact h.armed.2
  change word (run x 11) (site n) 4=8
  rw [Cut.chip (h.packet.after 11 (m:=26) (by decide)) (r:=11) (by omega) (by decide)]
  cases a <;> cases b <;> decide +kernel

theorem Fits.missing (h : Fits x n a b) (e : a≠b) : Column.Heartbeat.breaks x (date n) := by
  apply Column.Heartbeat.missing h.armed
  rw [show date n+1=11*2+flightTime n by unfold date flightTime;omega]
  exact h.armed.report (h.onset e)

theorem Fits.pair (h : Fits x n a b) (e : a≠b) :
    First (double (trace x 2)) (date n) := by
  have z := h.missing e
  rw [show date n=date n-1+1 by unfold date;omega,
    Column.Heartbeat.pair_time h.armed] at z
  refine ⟨⟨by unfold date;omega,z.1.1,?_⟩,?_⟩
  · have q := z.1.2
    rw [Nat.sub_add_cancel (by unfold date;omega : 1≤date n)] at q
    exact q
  rintro j l ⟨u,b,c⟩
  apply z.2 (j-1) (by omega)
  exact ⟨b,by rw [Nat.sub_add_cancel u];exact c⟩

theorem Fits.lock (h : Fits x n b b) : Cut.Locked (slide (run x 7) (site n+4)) 8 := by
  have y := h.packet.after 7 (m:=34) (by decide)
  constructor
  · intro i l
    rw [slide]
    by_cases g : i< -5
    · rw [Cut.baseRun h.1 7 _ (by omega)]
      exact same (by omega)
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑j-5 := ⟨(i+5).toNat,by omega⟩
    rw [show ↑j-5+(site n+4)=site n-22+↑(7:Nat)+↑(14+j:Nat) by omega,←y _ (by omega)]
    have e : ∀ b : Bool,∀ j : Fin 11,
        (evolve (packed b b) 7).testBit (14+j.val)=bit (18+39*↑(8:Nat)+(↑j.val-5-6)) := by
      decide +kernel
    exact e b ⟨j,by omega⟩
  rw [slideWord,Cut.chip y (r:=25) (by omega) (by decide)]
  cases b <;> decide +kernel

theorem Fits.quiet (h : Fits x n b b) : ¬rings x := by
  rintro ⟨t,u⟩
  by_cases l : t<7
  · exact (Cut.baseRun h.1 t).quiet (by unfold site;omega) (by unfold site;omega) u
  obtain ⟨j,rfl⟩ : ∃ j : Nat,t=7+j := ⟨t-7,by omega⟩
  have k := (h.lock.keep (by decide) j).1
  rw [slideRun,←run_add] at k
  have g : Base (run x (7+j)) (site n+10) (18+39*↑((8+j)%11)) := by
    intro i l
    have a := k (i-(site n+4)) (by omega)
    rw [slide,Int.sub_add_cancel,show i-(site n+4)-6=i-(site n+10) by omega] at a
    exact a
  exact g.quiet (by unfold site;omega) (by unfold site;omega) u

theorem Fits.unchanged (h : Fits x n b b) (t : Nat) :
    run x t 2=Column.Heartbeat.high n t := Column.Heartbeat.forever h.armed h.quiet t

theorem Fits.noPair (h : Fits x n b b) (t : Nat) : ¬double (trace x 2) t := by
  rintro ⟨u,c,d⟩
  apply h.quiet
  apply (Column.equivalence h.armed).mp
  exact ⟨t-1,c,by rw [Nat.sub_add_cancel u];exact d⟩

theorem Fits.truth (h : Fits x n a b) : (∃ t,double (trace x 2) t) ↔ a≠b := by
  refine ⟨fun ⟨t,u⟩ r => ?_,fun e => ⟨_,(h.pair e).1⟩⟩
  subst a;exact h.noPair _ u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Gate
