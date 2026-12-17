import Rule30.PentaTollEastStrikeGridFifoCadenceDropWidth

/-! Missing eastern rays are reconstructed using a finite simulation
of the identified initial row. The simulated time is strictly below
the cutoff. Every other query must have an actual recorded sample. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1400

def reduced (i : Int) (t : Nat) := t%2^(((t:Int)-i).toNat+1)
def memory (y : Row) (i : Int) (t : Nat) :=
  if (t:Int)<i then false else run y (reduced i t) (↑(reduced i t)-(↑t-i))

theorem cost (i : Int) (t cut : Nat) (h : (t:Int)<i+↑cut.log2) (b : i≤t) :
    ((t:Int)-i).toNat<cut.log2 ∧ reduced i t<cut := by
  have l : ((t:Int)-i).toNat<cut.log2 := by omega
  have z : cut≠0 := by intro e;rw [e] at l;simp [Nat.log2] at l
  exact ⟨l,Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) l) (Nat.log2_self_le z))⟩

theorem remembered (y : Row) (blank : ∀i : Int,0<i → y i=false) (i : Int) (t : Nat) :
    memory y i t=run y t i := by
  rw [memory]
  split
  · have q := Cascade.ahead y 0 blank t ((t:Int)-i) (by omega)
    rwa [Cascade.frame,show 0+(t:Int)-(↑t-i)=i by omega,eq_comm] at q
  have q := Glide.periodic y blank ((t:Int)-i).toNat t
  rw [Cascade.frame,Cascade.frame,Int.zero_add,Int.zero_add,
    show (↑((t:Int)-i).toNat:Int)=↑t-i by omega,show (t:Int)-(↑t-i)=i by omega] at q
  exact q

def addr (d t : Nat) := Reader.site t-↑(8*d:Nat)
def eligible (d cut t : Nat) := addr d t+↑cut.log2≤t
def whenAt (d t : Nat) := request (addr d t) t
def present (d cut : Nat) (v : Word) (t : Nat) :=
  decide (addr d t+↑cut.log2≤t → whenAt d t<cut+v.length)
def history (y : Row) (d cut : Nat) (v : Word) (t : Nat) :=
  if addr d t+↑cut.log2≤t then play v (whenAt d t-cut) else memory y (addr d t) t

def supplied (d cut : Nat) (v : Word) (f : Bits) (t : Nat) :=
  eligible d cut t ∧ cut<whenAt d t ∧ whenAt d t<cut+v.length ∧
    play v (whenAt d t-cut)=f t

def test (y : Row) (c : Settings) (d cut : Nat) (v : Word) (i : Nat) :=
  let f := history y d cut v
  decide (cut.log2+8≤i) && (c.receipts f (i+1)).all (present d cut v) && c.accepts f i

theorem possible (d cut : Nat) (f : Bits) (w : List Nat) :
    ∃k,∀u,k≤u → ∀t∈w,present d cut (segment f cut u) t=true := by
  obtain ⟨k,q⟩ := boundedList (w.map (whenAt d))
  refine ⟨k,?_⟩
  intro u l t b
  have := q _ (List.mem_map.mpr ⟨t,b,rfl⟩)
  rw [present,segmentLength]
  exact decide_eq_true (by omega)

variable {x y : Row} {d : Nat} (e : y=Glide.translated x (8*d)) (blank : ∀i : Int,0<i → y i=false)
include e blank

theorem used (cut u t : Nat) (b : present d cut (segment (trace y) cut u) t=true)
    (l : eligible d cut t) :
    supplied d cut (segment (trace y) cut u) (Reader.trace x) t := by
  obtain ⟨a,r⟩ := late y blank cut (addr d t) t l
  have z := (of_decide_eq_true b) l
  rw [segmentLength] at z
  refine ⟨l,a,by rw [segmentLength];exact z,?_⟩
  apply Eq.trans (segmentAt _ _ _ _ (Nat.le_of_lt a) z)
  rw [r,e,Glide.moved,addr,Int.sub_add_cancel]
  rfl

theorem restored (cut u t : Nat) (b : present d cut (segment (trace y) cut u) t=true) :
    history y d cut (segment (trace y) cut u) t=Reader.trace x t := by
  rw [history]
  split
  · rename_i g
    exact (used e blank cut u t b g).2.2.2
  rw [remembered _ blank,e,Glide.moved,addr,Int.sub_add_cancel]
  rfl

theorem correct (c : Settings) (cut u i : Nat)
    (b : test y c d cut (segment (trace y) cut u) i=true) :
    cut.log2+8≤i ∧ c.accepts (Reader.trace x) i=true ∧
    ∀t∈c.receipts (Reader.trace x) (i+1),eligible d cut t →
      supplied d cut (segment (trace y) cut u) (Reader.trace x) t := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at b
  obtain ⟨⟨l,w⟩,a⟩ := b
  have h := c.consistent (history y d cut (segment (trace y) cut u)) (Reader.trace x) i
    (fun t m => restored e blank cut u t (w t m))
  refine ⟨l,h.2.symm.trans a,?_⟩
  rw [←h.1]
  exact fun t m => used e blank cut u t (w t m)

theorem complete (c : Settings) (cut i : Nat)
    (l : cut.log2+8≤i) (b : c.accepts (Reader.trace x) i=true) :
    ∃k,∀u,k≤u → test y c d cut (segment (trace y) cut u) i=true := by
  obtain ⟨k,q⟩ := possible d cut (trace y) (c.receipts (Reader.trace x) (i+1))
  refine ⟨k,?_⟩
  intro u a
  have h := c.consistent (Reader.trace x) (history y d cut (segment (trace y) cut u)) i
    (fun t m => (restored e blank cut u t (q u a t m)).symm)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,←h.1,←h.2]
  exact ⟨⟨l,q u a⟩,b⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
