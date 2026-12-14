import Rule30.ActionTable
import Rule30.ActionCoverage

/-!
One fixed 26-cell exterior realizes every possible boundary action on
the four adjacent cells. The waits in this construction are observer
choices. The same register traverses all the intervening states.
-/
namespace Rule30.Actions
open Arithmetic Plan.Packed
open Cover

def program : Nat := 40198734

def layout (q : Register) : Nat → Bool
  | 0 => q.d
  | 1 => q.c
  | 2 => q.b
  | 3 => q.a
  | j+4 => program.testBit j

def seedRow (q : Register) : Row := fun i =>
  if i < 0 then false else layout q i.toNat

theorem finite (q : Register) (i : Int) (out : i<0 ∨ 30 ≤ i) : seedRow q i = false := by
  unfold seedRow
  split
  · rfl
  rw [show i.toNat=i.toNat-4+4 by omega,layout]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show program < 2^26 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The moving four-bit register, ordered from right to left. -/
def read (t : Nat) (q : Register) : Register :=
  Table.top (strip (seedRow q) 3 t)

theorem positions (t : Nat) (q : Register) :
    read t q = ⟨run (seedRow q) t (t+3),run (seedRow q) t (t+2),
      run (seedRow q) t (t+1),run (seedRow q) t t⟩ := by
  simp only [read,Table.top,strip,Cascade.frame]
  congr 1 <;> congr 1 <;> omega

private theorem independent (x y : Register) (t : Nat) (i : Int) (hi : i < 0) :
    Cascade.frame (seedRow x) 3 t i = Cascade.frame (seedRow y) 3 t i := by
  induction t generalizing i with
  | zero =>
    simp only [Cascade.frame,run,seedRow]
    rw [if_neg (by omega), if_neg (by omega)]
    rw [show ((3:Int)+↑(0:Nat)-i).toNat = ((3:Int)+↑(0:Nat)-i).toNat-4+4 by omega]
    rfl
  | succ t ih =>
    rw [Cascade.update,Cascade.update,ih i hi,ih _ (by omega),ih _ (by omega)]

private def controls (t : Nat) := trace (seedRow (lane 0)) 3 t

private theorem common (t : Nat) (q : Register) : trace (seedRow q) 3 t = controls t := by
  unfold controls
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace,trace,ih,edge,edge,independent q (lane 0) t (-1) (by decide),
      independent q (lane 0) t (-2) (by decide)]

theorem classified (t : Nat) : read t = (Table.summary (controls t)).apply := by
  funext x
  rw [read,← physical,Table.summarizes,common]
  rfl

private theorem simulate {r j : Nat} {x : Row} {o : Int}
    (h : ∀ i : Nat, bit 128 r i j = x (o+i)) (t i : Nat) :
    bit 128 (advance r t) i j = run x t (o+t+i) := by
  induction t generalizing x o r with
  | zero => simpa [advance,run] using h i
  | succ t ih =>
    rw [advance,show t+1=1+t by omega, run_add,
      show o+↑(1+t)+i = o+1+↑t+i by omega]
    apply ih
    intro k
    rw [update_bit,h,h,h,run]
    simp only [step,run]
    congr 1 <;> congr 1 <;> omega

private def peek (r j : Nat) : Register :=
  ⟨bit 128 r 3 j,bit 128 r 2 j,bit 128 r 1 j,bit 128 r 0 j⟩

private theorem every_lane (x : Register) : ∃ j < 16, lane j = x := by
  refine ⟨x.a.toNat+2*x.b.toNat+4*x.c.toNat+8*x.d.toNat,?_⟩
  rcases x with ⟨a,b,c,d⟩
  decide +revert +kernel


private def entry (k j : Nat) := peek seed (16*k+j)

private theorem start (j : Nat) (hj : j < 16) : entry 0 j = lane j :=
  (show ∀ l : Fin 16, entry 0 l.val = lane l.val by decide +kernel) ⟨j,hj⟩

set_option maxHeartbeats 3000000 in
set_option exponentiation.threshold 4000 in
private theorem states (i k j : Nat) (hk : k < 8) (hj : j < 16) :
    bit 128 seed i (16*k+j) = seedRow (entry k j) i ∧
    bit 128 finish i (16*k+j) = seedRow (entry ((k+1)%8) j) i := by
  by_cases lt : i < 30
  · have h (s : Fin 30) (a : Fin 8) (b : Fin 16) :
        bit 128 seed s.val (16*a.val+b.val) = seedRow (entry a.val b.val) s.val ∧
        bit 128 finish s.val (16*a.val+b.val) =
          seedRow (entry ((a.val+1)%8) b.val) s.val := by decide +revert +kernel
    exact h ⟨_,lt⟩ ⟨_,hk⟩ ⟨_,hj⟩
  rw [finite _ _ (by omega),finite _ _ (by omega)]
  have le : 2^3840 ≤ 2^(128*i+(16*k+j)) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) le),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) le)⟩

private theorem simulate_entry (i k j t : Nat) (hk : k < 8) (hj : j < 16) :
    bit 128 (advance seed t) i (16*k+j) = run (seedRow (entry k j)) t (t+i) := by
  have ok (n : Nat) : bit 128 seed n (16*k+j) = seedRow (entry k j) (0+n) := by
    simpa using (states n k j hk hj).1
  simpa using simulate ok t i

private theorem block_read (t k j : Nat) (hk : k < 8) (hj : j < 16) :
    read t (entry k j) = peek (advance seed t) (16*k+j) := by
  rw [positions,peek]
  simp only [simulate_entry _ _ _ _ hk hj]
  simp

private theorem previous (x y : Row) (s : Nat)
    (eq : ∀ i : Nat, run x s (s+i) = y i) (t i : Nat) :
    run x (s+t) ((s+t:Nat)+i : Int) = run y t (t+i) := by
  induction t generalizing i with
  | zero => simpa [run] using eq i
  | succ t ih =>
    have align (z : Row) (n i : Nat) :
        run z (n+1) (↑(n+1:Nat)+↑i) =
        localRule (run z n (↑n+↑i)) (run z n (↑n+↑(i+1:Nat))) (run z n (↑n+↑(i+2:Nat))) := by
      rw [run,step]
      congr 1 <;> congr 1 <;> omega
    rw [← Nat.add_assoc,align,align,ih,ih,ih]

private theorem slide (t k j : Nat) (hk : k < 8) (hj : j < 16) :
    read (8192+t) (entry k j) = read t (entry ((k+1)%8) j) := by
  have eq (i : Nat) :
      run (seedRow (entry k j)) 8192 (↑(8192:Nat)+i) = seedRow (entry ((k+1)%8) j) i := by
    rw [← simulate_entry i k j 8192 hk hj, returns]
    exact (states i k j hk hj).2
  have r := previous _ _ _ eq t
  rw [positions,positions]
  congr 1
  · exact r 3
  · exact r 2
  · exact r 1
  · simpa using r 0

private theorem translated (k t j : Nat) (hj : j < 16) :
    read (8192*k+t) (lane j) = read t (entry (k%8) j) := by
  induction k generalizing t with
  | zero => simp [start j hj]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_assoc,ih,slide _ _ _ (by omega) hj,
      show (k%8+1)%8=(k+1)%8 by omega]

theorem periodic (t : Nat) : read (65536+t) = read t := by
  funext x
  obtain ⟨j,hj,rfl⟩ := every_lane x
  rw [show 65536=8192*8 by decide,translated _ _ _ hj,start j hj]

theorem compose (k t : Nat) (x : Register) :
    read (8192*k+t) x = read t (read (8192*k) x) := by
  obtain ⟨j,hj,rfl⟩ := every_lane x
  rw [translated _ _ _ hj]
  have eq := translated k 0 j hj
  rw [Nat.add_zero] at eq
  rw [eq]
  rfl

private def packedProbe (r k i : Nat) :=
  if i=0 then (peek r (16*k+0)).a
  else if i<3 then (peek r (16*k+(i-1))).b
  else if i<7 then (peek r (16*k+(i-3))).c
  else (peek r (16*k+(i-7))).d

private theorem key_match (r k i : Nat) :
    (sliceKey (r >>> (16*k))).testBit i = (decide (i < 13) && packedProbe r k i) := by
  let s := r >>> (16*k)
  change ((s >>> 384 &&& ones 1) ||| ((s >>> 256 &&& ones 2) <<< 1) |||
    ((s >>> 128 &&& ones 4) <<< 3) ||| ((s &&& ones 6) <<< 7)).testBit i = _
  simp only [s,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    ones_bit,packedProbe,peek,bit]
  rcases show i=0 ∨ (0<i ∧ i<3) ∨ (3≤i ∧ i<7) ∨ (7≤i ∧ i<13) ∨ 13≤i by omega with
    rfl | h | h | h | h
  · simp; congr 1; omega
  · simp [show i≠0 by omega,show ¬i<1 by omega,show i≥1 by omega,h.2,
       show ¬i≥3 by omega,show ¬i≥7 by omega,show i-1<2 by omega,show i<13 by omega]
    congr 1; omega
  · simp [show i≠0 by omega,show ¬i<1 by omega,show ¬i<3 by omega,h.1,h.2,
       show ¬i≥7 by omega,show ¬i-1<2 by omega,show i-3<4 by omega,show i<13 by omega]
    congr 1; omega
  · simp [show i≠0 by omega,show ¬i<1 by omega,show ¬i<3 by omega,show ¬i<7 by omega,
       h.1,h.2,show ¬i-1<2 by omega,show ¬i-3<4 by omega,show i-7<6 by omega]
  simp [show ¬i<1 by omega,show ¬i-1<2 by omega,show ¬i-3<4 by omega,
    show ¬i-7<6 by omega,show ¬i<13 by omega]

private theorem measured_at (t k : Nat) (hk : k < 8) :
    sliceKey ((advance seed t) >>> (16*k)) = signature (read (8192*k+t)) := by
  have eq (j : Nat) (hj : j < 16) :
      read (8192*k+t) (lane j) = peek (advance seed t) (16*k+j) := by
    rw [translated _ _ _ hj,Nat.mod_eq_of_lt hk,block_read _ _ _ hk hj]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [key_match,signature,pack_bit]
  by_cases lt : i < 13
  · rw [packedProbe,probe,eq _ (by omega),eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  simp [lt]


private theorem raw (t : Nat) : sliceKey (advance seed t) = signature (read t) := by
  simpa using measured_at t 0 (by decide)

private def Good (q : Register) := q.a=false ∧ q.b=false ∧ q.d=false

private theorem choose (p : Table) : ∃ k < 8, Good (p.apply (entry k 0)) := by
  have base (a b : Bool) :
      let k := a.toNat+2*b.toNat
      k<4 ∧ (entry k 0).a = a ∧ (entry k 0).b = b ∧
      entry (k+4) 0 = {entry k 0 with d:= !(entry k 0).d} := by decide +revert +kernel
  let a := p.a
  let b := p.b a
  let k := a.toNat+2*b.toNat
  obtain ⟨hk,ha,hb,flip⟩ := base a b
  change k < 4 at hk
  by_cases h : (entry k 0).d = p.d a b (entry k 0).c
  · refine ⟨k,by omega,?_⟩
    simp [Good,Table.apply,ha,hb,h,a,b,k]
  have ne : (!(entry k 0).d) = p.d a b (entry k 0).c :=
    (show ∀ x y : Bool, x ≠ y → (!x)=y by decide) _ _ h
  refine ⟨k+4,by omega,?_⟩
  rw [flip]
  simp [Good,Table.apply,ha,hb,ne,a,b,k]

private theorem normalized (p : Table) (h : Good (p.apply (lane 0))) :
    ∃ t < 65536, read t = p.apply := by
  let i := signature p.apply
  have a : i.testBit 0 = false := by
    rw [show i=signature p.apply by rfl,signature,pack_bit]
    exact h.1
  have b : i.testBit 1 = false := by
    rw [show i=signature p.apply by rfl,signature,pack_bit]
    exact h.2.1
  have d : i.testBit 7 = false := by
    rw [show i=signature p.apply by rfl,signature,pack_bit]
    exact h.2.2
  obtain ⟨t,ht,hit⟩ := reaches (bound p.apply) a b d
  let k := pick (advance seed t)
  have hk : k<8 := pick_lt _
  refine ⟨8192*k+t,by omega,?_⟩
  have sig : signature (read (8192*k+t)) = signature p.apply :=
    (measured_at t k hk).symm.trans hit
  rw [classified] at sig ⊢
  exact unique sig

theorem realizes (p : Table) : ∃ t < 65536, read t = p.apply := by
  obtain ⟨k,hk,good⟩ := choose p
  let q := (Table.summary (controls (8192*k))).thenDo p
  have eq (x : Register) : q.apply x = p.apply (read (8192*k) x) := by
    rw [classified,Table.comp]
  have g : Good (q.apply (lane 0)) := by
    have ent := translated k 0 0 (by decide)
    rw [Nat.add_zero,Nat.mod_eq_of_lt hk] at ent
    rw [eq,ent]
    exact good
  obtain ⟨t,ht,hit⟩ := normalized q g
  let n := 8192*(8-k)+t
  have h : read n = p.apply := by
    funext x
    rw [compose,hit,eq,← compose,show 8192*(8-k)+8192*k=65536+0 by omega,periodic]
    rfl
  by_cases lt : n < 65536
  · exact ⟨n,lt,h⟩
  refine ⟨n-65536,by unfold n;omega,?_⟩
  rw [← periodic,show 65536+(n-65536)=n by omega,h]

private def seek (r i a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => if sliceKey r = i then a else seek (update 128 r) i (a+1) n

private theorem seek_ok {r t n i : Nat} (a : Nat) (lt : t < n) (hit : sliceKey (advance r t) = i) :
    ∃ k < n, seek r i a n = a+k ∧ sliceKey (advance r k) = i := by
  induction n generalizing a r t with
  | zero => omega
  | succ n ih =>
    rw [seek]
    split
    · rename_i eq;exact ⟨0,by omega,rfl,eq⟩
    cases t with
    | zero => exact False.elim (by rw [advance] at hit; contradiction)
    | succ t =>
      obtain ⟨k,hk,e,f⟩ := ih (a+1) (t:=t) (by omega) hit
      exact ⟨k+1,by omega,by omega,f⟩

def phase (p : Table) := seek seed (signature p.apply) 0 65536

theorem phase_ok (p : Table) : phase p < 65536 ∧ read (phase p) = p.apply := by
  obtain ⟨t,ht,eqt⟩ := realizes p
  have hit : sliceKey (advance seed t) = signature p.apply := by rw [raw,eqt]
  obtain ⟨k,hk,eq,ok⟩ := seek_ok 0 ht hit
  rw [Nat.zero_add] at eq
  rw [phase,eq]
  rw [raw,classified] at ok
  exact ⟨hk,(classified k).trans (unique ok)⟩

theorem arbitrary_controls (w : List Signal) (x : Tape) :
    read (phase (Table.summary w)) (Table.top x) = Table.top (scan w x) := by
  rw [(phase_ok _).2, Table.summarizes]

def result (ops : Nat → Table) : Nat → Table
  | 0 => Table.identity
  | n+1 => (result ops n).thenDo (ops n)

/-- A schedule fixed by the requested instructions, independent of
the data. The automaton is never edited and no state is held still. -/
def time (ops : Nat → Table) : Nat → Nat
  | 0 => 0
  | n+1 => 65536*(n+1) + phase (result ops (n+1))

theorem between (ops : Nat → Table) (n : Nat) :
    65536*n ≤ time ops n ∧ time ops n < 65536*(n+1) := by
  cases n with
  | zero => simp [time]
  | succ n =>
    have lt := (phase_ok (result ops (n+1))).1
    rw [time]; omega

theorem growing (ops : Nat → Table) (n : Nat) :
    time ops n < time ops (n+1) ∧ time ops (n+1) - time ops n < 131072 := by
  have h := between ops n
  have k := between ops (n+1)
  omega

private theorem remove_periods (n t : Nat) : read (65536*n+t) = read t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (65536*n),Nat.add_assoc,periodic,ih]

theorem scheduled (ops : Nat → Table) (n : Nat) : read (time ops n) = (result ops n).apply := by
  cases n with
  | zero =>
    funext q
    rw [time,result,Table.identity_apply]
    rfl
  | succ n => rw [time,remove_periods,(phase_ok _).2]

theorem next (ops : Nat → Table) (n : Nat) (q : Register) :
    read (time ops (n+1)) q = (ops n).apply (read (time ops n) q) := by
  rw [scheduled,scheduled,result,Table.comp]

/-- Every thirteen-bit identifier is realized by some time in the cycle. -/
theorem every_identifier (i : Nat) (hi : i < 8192) :
    ∃ t < 65536, signature (read t) = i := by
  obtain ⟨t,ht,h⟩ := realizes (decode i)
  exact ⟨t,ht,by rw [h,encode_decode hi]⟩

/-- Within this orbit two phases are identical as maps exactly if they
have equal identifiers. -/
theorem equal_iff (s t : Nat) :
    read s = read t ↔ signature (read s) = signature (read t) := by
  rw [classified,classified]
  exact ⟨congrArg _,unique⟩

end Rule30.Actions
