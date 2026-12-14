import Rule30.Quad.ShuttleLiteral

/-!
A fixed finite detector of the selector on every cycle. A 32-bit
window far enough inside the controller certifies phase regardless
of the changing input. The full detector is a consecutive word.
-/
namespace Rule30.Quad.Shuttle.Mux
open Packet (Has evolve)
open Plan.Packed
open Radial (nor)

def stamp (late : Bool) := if late then 0x21cd776c else 0x8450470e
def moment (late : Bool) := if late then 811 else 0
def bits (late : Bool) := if late then secondBits >>> 2237 else initialBits >>> 4507
def mask := 0xffffffff

def matchesAt (late : Bool) (u off : Nat) := ((u >>> off) &&& mask) == stamp late

def scan (late : Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, t, off, u => (matchesAt late u off == (t==moment late)) &&
    scan late n (t+1) (off-1) (update 1 u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem checked : ∀ late : Bool, scan late 2270 0 4507 initialBits=true := by decide +kernel

private theorem scan_ok {late : Bool} {n t off u : Nat} (h : scan late n t off u=true)
    (i : Nat) (hi : i<n) : matchesAt late (evolve u i) (off-i)=true ↔ t+i=moment late := by
  induction i generalizing n t off u with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan,Bool.and_eq_true,beq_iff_eq] at h
      rw [Nat.sub_zero,Nat.add_zero,evolve,h.1,beq_iff_eq]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan,Bool.and_eq_true] at h
      rw [evolve,show off-(i+1)=off-1-i by omega,ih h.2 (by omega)]
      omega

set_option maxRecDepth 2500
set_option maxHeartbeats 3000000

def image (late b : Bool) := join 1 2303 (bits late) b.toNat

private def detector (n a : Nat) : Detector :=
  ⟨-2302,List.ofFn (fun i : Fin (n+1) => a.testBit i.val),by simp⟩

def watch (late b : Bool) := detector 2303 (image late b)

variable {x : Row} {late b : Bool}

private theorem fires (n a : Nat) :
    (detector n a).fires x ↔ Has x (-2302) (n+1) a := by
  constructor
  · intro h i hi
    have b := h ⟨i,by simp [detector,hi]⟩
    simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using b.symm
  intro h i
  have b := i.isLt
  simp only [detector,List.length_ofFn] at b
  simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using (h i.val b).symm

theorem triggered : (watch late b).fires x ↔ Has x (-2302) 2304 (image late b) :=
  fires 2303 (image late b)

theorem home (late : Bool) (h : if late then Ready x 0 far near 0 else Ready x 0 near far 0)
    (b : Bool) : (watch late b).fires x ↔ x 1=b := by
  rw [triggered]
  have u : Has x (-2302) 2303 (bits late) := by
    intro i hi
    cases late with
    | false =>
      have z := primary.strip (show Ready x 0 near far 0 from h)
      rw [bits,if_neg (by decide),Nat.testBit_shiftRight,z _ (by omega)]
      congr 1
      omega
    | true =>
      have z := secondary.strip (show Ready x 0 far near 0 from h)
      rw [bits,if_pos rfl,Nat.testBit_shiftRight,z _ (by omega)]
      congr 1
      omega
  constructor
  · intro e
    have a := (Packet.Has.split (n:=2303) (m:=1) e).2 0 (by decide)
    rw [show (-2302:Int)+↑(2303:Nat)+↑(0:Nat)=1 by decide] at a
    exact a.symm.trans (by cases b <;> decide)
  intro e
  apply u.append (m:=1) (b:=b.toNat)
  intro i hi
  rw [show i=0 by omega,show (-2302:Int)+↑(2303:Nat)+↑(0:Nat)=1 by decide,e]
  cases b <;> decide

private theorem stamp_bit (late b : Bool) (i : Nat) (hi : i<32) :
    (image late b).testBit i= (stamp late).testBit i := by
  have e := join_left (L:=1) (j:=0) (x:=bits late) (y:=b.toNat)
    (show 0<1 by decide) (show i<2303 by omega)
  have a : ∀ u : Bool, ∀ j : Fin 32, (bits u).testBit j.val=(stamp u).testBit j.val :=
    by decide +kernel
  simp only [bit,Nat.one_mul,Nat.add_zero] at e
  exact e.trans (a late ⟨_,hi⟩)

private theorem lock (h : Ready x 0 near far 0) {t : Nat} (ht : t<2270)
    (e : (watch late b).fires (run x t)) : t=moment late := by
  have z := (primary.strip h).after (m:=4507-t+32) t (by omega)
  have y : matchesAt late (evolve initialBits t) (4507-t)=true := by
    rw [matchesAt,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show mask=ones 32 by decide,ones_bit]
    by_cases small : i<32
    · rw [decide_eq_true small,Bool.and_true,Nat.testBit_shiftRight,z _ (by omega),
        ←stamp_bit late b i small,(triggered.mp e) i (by omega)]
      congr 1
      omega
    rw [decide_eq_false small,Bool.and_false]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show stamp late<2^32 by cases late <;> decide)
      (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))).symm
  have k := (scan_ok (checked late) t ht).mp y
  omega

theorem one (h : Ready x 0 near far 0) (late b : Bool) (t : Nat) (ht : t<2270) :
    (watch late b).fires (run x t) ↔ t=moment late ∧ run x t 1=b := by
  have r : if late then Ready (run x (moment late)) 0 far near 0
      else Ready (run x (moment late)) 0 near far 0 := by
    cases late
    · exact h
    exact h.commit.1
  constructor
  · intro e
    have z := lock h ht e
    rw [z] at e ⊢
    exact ⟨rfl,(home _ r b).mp e⟩
  rintro ⟨rfl,u⟩
  exact (home _ r b).mpr u

theorem timed (h : Ready x 0 near far 0) (late b : Bool) (t : Nat) :
    (watch late b).fires (run x t) ↔ t%2270=moment late ∧ run x t 1=b := by
  have z : Ready (run x (t/2270*2270)) 0 near far 0 := by
    have u := h.all (t/2270)
    rw [show origin 0 0 (t/2270)=0 by simp [origin]] at u
    exact u
  have y := one z late b (t%2270) (by omega)
  rwa [←run_add,show t/2270*2270+t%2270=t by omega] at y

theorem first (p q a b c : Bool) (t : Nat) (ht : t<2270) :
    (watch true c).fires (run (start p q a b) t) ↔ t=811 ∧ nor p q=c := by
  have h := launch p q a b
  rw [one h.control true c t ht,show moment true=811 by rfl]
  constructor
  · rintro ⟨rfl,e⟩
    exact ⟨rfl,h.returned.symm.trans e⟩
  rintro ⟨rfl,e⟩
  exact ⟨rfl,h.returned.trans e⟩

theorem selected (p q a b r : Bool) :
    let c := nor p q
    (watch c r).fires (run (start p q a b) (2270+moment c)) ↔
      r=(!(if c then b else a)) := by
  dsimp only
  have h := launch p q a b
  have g := (autonomous p q a b).read
  rw [timed h.control]
  cases e : nor p q
  · rw [e,choice,if_neg (by decide)] at g
    have u := g.2.2.2.1
    rw [snapshot,←run_add] at u
    change run (start p q a b) (2270+moment false) 1=(!a) at u
    rw [u,if_neg (by decide),and_iff_right (by decide)]
    exact eq_comm
  rw [e,choice,if_pos rfl] at g
  have u := g.2.2.2.2.1
  rw [snapshot,←run_add] at u
  change run (start p q a b) (2270+moment true) 1=(!b) at u
  rw [u,if_pos rfl,and_iff_right (by decide)]
  exact eq_comm

end Rule30.Quad.Shuttle.Mux
