import Rule30.Quad.Alarm

/-!
A checked simulation of a fixed growing word recurrence. Each step
returns an actual carrier and samples the current word at a fixed
location. The machine represented here has no established reduction
from a universal source.
-/
namespace Rule30.Quad.Compact
open Station (Ready seed wire)

def done (a : Nat) := (sampleWord a).testBit 0 = true

theorem observed {x : Row} {a : Nat} {b : Bool} (h : Ready x processor b) (r : Suffix x 1 a) :
    run x 35 1 = (sampleWord a).testBit 0 := ((exposure h r).2 0).symm

def simulation : Simulation cycle done alarm where
  Rel a x := Suffix x 1 a ∧ ∃ b, Ready x processor b
  finish := by
    rintro a x ⟨s,b,p⟩ z
    exact ⟨35,fires.mpr ⟨(exposure p s).1.marker,(observed p s).trans z⟩⟩
  advance := by
    rintro a x ⟨s,b,p⟩ z
    have h := step p s
    refine ⟨272,by decide,⟨h.2,_,h.1⟩,?_⟩
    intro i hi hit
    obtain ⟨m,r⟩ := fires.mp hit
    have e := (phase_one p i hi).mp m
    subst i
    exact z ((observed p s).symm.trans r)

theorem correct (b : Bool) (u : Nat) :
    Halts cycle done (Station.payload b u) ↔ alarm.eventually (seed processor b u) :=
  simulation.correct ⟨initial b u,b,Station.prepared processor b u⟩

theorem timed (b : Bool) (u t : Nat) :
    alarm.fires (run (seed processor b u) t) ↔
      ∃ k, t=k*272+35 ∧ done (history (Station.payload b u) k) := by
  have p := Station.prepared processor b u
  rw [reports p]
  exact exists_congr fun k => and_congr_right fun _ => by
    have mk := p.forever k
    rw [period] at mk
    rw [←mk.read,observed mk (epochs p (initial b u) k)]
    rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem early : ∀ i : Fin 4,
    (sampleWord (history (Station.payload true 132) i.val)).testBit 0=false := by
  decide +kernel

theorem first_report :
    alarm.fires (run Fresh.start 1123) ∧ ∀ t<1123, ¬alarm.fires (run Fresh.start t) := by
  constructor
  · rw [fires]
    exact ⟨(phase_iff (Station.prepared processor true 132) 1123).mpr ⟨4,rfl⟩,
      Fresh.autonomous.2.2.2.1⟩
  intro t ht hit
  obtain ⟨k,e,d⟩ := (timed true 132 t).mp hit
  have z := early ⟨k,by omega⟩
  exact Bool.noConfusion (z.symm.trans d)

/-- Little-endian data to the right of the 13 carrier sites. -/
def input : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2*input bs

def make (w : List Bool) := seed processor true (input w)

def encoding (k p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => wire processor (k+i.val)),by
    rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := 1-k
  data w := List.ofFn fun i : Fin (k+1+(Station.payload true (input w)).log2) => make w (1-k+i.val)

private theorem wrap {k p : Nat} (hp : 0<p)
    (e : ∀ i≥k, wire processor (i+p)=wire processor i) (n : Nat) :
    wire processor (k+n)=wire processor (k+n%p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have u := Nat.add_mod_right j p
    rw [h] at u
    rw [show k+n=k+j+p by omega,e _ (by omega),ih j (by omega),u]

theorem physical (k p : Nat) (hp : 0<p)
    (e : ∀ i≥k, wire processor (i+p)=wire processor i) (w : List Bool) :
    (encoding k p hp).row w=make w := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp e,make,seed,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [make,seed,if_neg (by omega)]
  have h := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (Nat.lt_log2_self (n:=Station.payload true (input w)))
    (Nat.pow_le_pow_right (show 0<2 by decide) (show
      (Station.payload true (input w)).log2+1 ≤ (i-1).toNat by omega)))
  simpa [Period.read] using h

theorem encoded :
    ∃ k p : Nat, ∃ hp : 0<p, k+p ≤ (Station.device processor).state.count ∧
      ∀ w, simulation.Rel (Station.payload true (input w)) ((encoding k p hp).row w) := by
  obtain ⟨k,p,hp,bd,e⟩ := (Station.device processor).periodic
  refine ⟨k,p,hp,bd,fun w => ?_⟩
  rw [physical k p hp e]
  exact ⟨initial _ _,true,Station.prepared _ _ _⟩

end Rule30.Quad.Compact
