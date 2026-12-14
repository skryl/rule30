import Rule30.Quad.GliderTrigger

/-! A tape of arbitrary independent records, listed in encounter order.
At each arrival the unread part has exactly its prescribed preparation
for the next operation. -/
namespace Rule30.Quad.Glider
open Packet Ruler

abbrev Data := Nat → Bool

def slot (j : Int) (i : Nat) : Int := j-523*(↑i+1)

def index (j : Int) := (-1-j).toNat/523

def contents (d : Data) (j : Int) :=
  let i := index j
  (tile (d i) (20+24*i)).testBit (j-slot 0 i).toNat

def line (d : Data) (a b : Bool) (m : Row) : Row := fun j =>
  if j<0 then contents d j
  else if j<510 then (gate a b).testBit j.toNat else Hidden.bank m (j-510)

def Tape (x : Row) (j : Int) (p : Nat) (d : Data) :=
  ∀ i : Nat,Has x (slot j i) 523 (tile (d i) (p+24*i))

theorem prepared (d : Data) (a b : Bool) (m : Row) :
    Start (line d a b m) m a b ∧ Tape (line d a b m) 0 20 d := by
  constructor
  · constructor
    · intro i hi
      rw [line,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑i).toNat=i by omega]
    intro i hi
    rw [line,if_neg (by omega),if_neg (by omega)]
  intro i k hk
  have neg : slot 0 i+↑k<0 := by unfold slot;omega
  rw [line,if_pos neg,contents,show index (slot 0 i+↑k)=i by unfold index slot;omega]
  rw [show (slot 0 i+↑k-slot 0 i).toNat=k by omega]

theorem encoded (d : Data) (a b : Bool) (m : Row) :
    line d a b m 19=a ∧ line d a b m 270=b ∧
    ∀ i, line d a b m (slot 0 i+267)=(tile (d i) (20+24*i)).testBit 267 := by
  obtain ⟨h,r⟩ := prepared d a b m
  exact ⟨(h.gate 19 (by decide)).symm.trans (inputs a b).1,
    (h.gate 270 (by decide)).symm.trans (inputs a b).2,fun i => (r i 267 (by decide)).symm⟩

theorem separate {d e : Data} {a b c f : Bool} {m q : Row}
    (h : line d a b m=line e c f q) : d=e ∧ a=c ∧ b=f := by
  obtain ⟨u,v,r⟩ := encoded d a b m
  obtain ⟨w,z,s⟩ := encoded e c f q
  rw [h] at u v r
  refine ⟨?_,u.symm.trans w,v.symm.trans z⟩
  funext i
  have eq := (r i).symm.trans (s i)
  have neq := literal (20+24*i)
  have inj (g : Bool → Bool) (diff : g false≠g true) (a b : Bool) (eq : g a=g b) : a=b := by
    cases a <;> cases b <;> first | rfl | exact False.elim (diff eq) | exact False.elim (diff eq.symm)
  exact inj (fun t => (tile t (20+24*i)).testBit 267) neq _ _ eq

/-- The periodic left background uses 23 records of 523 cells. -/
def left := contents (fun _ => false)

theorem period (j : Int) (neg : j<0) : left (j-12029)=left j := by
  have idx : index (j-12029)=index j+23 := by unfold index;omega
  unfold left contents
  rw [idx]
  dsimp only
  rw [tile_eq (p:=20+24*(index j+23)) (q:=20+24*index j) false (by omega),
    show j-12029-slot 0 (index j+23)=j-slot 0 (index j) by unfold slot;omega]

theorem tails {d : Data} {m : Row} {n r : Nat} (a b : Bool)
    (low : ∀ i≥n,d i=false) (high : ∀ i≥(r:Int),m i=false) (j : Int) :
    (j< -523*↑n → line d a b m j=left j) ∧
    (510+372*↑r≤j → line d a b m j=Hidden.bank Hidden.blank (j-510)) := by
  constructor
  · intro h
    rw [line,if_pos (by omega),contents,low (index j) (by unfold index;omega)]
    rfl
  intro h
  rw [line,if_neg (by omega),if_neg (by omega),Hidden.bank,high _ (by omega)]
  rfl

variable {x : Row} {j : Int} {p q t : Nat} {d : Data}

theorem Tape.aligned (h : Tape x j p d) (eq : p%46=q%46) : Tape x j q d := by
  intro i
  rw [tile_eq (q:=p+24*i) _ (by rw [Nat.add_mod q,Nat.add_mod p,eq])]
  exact h _

theorem Tape.tick (h : Tape x j p d) (r : Has x j 2 (rail p)) :
    Tape (frame x 1) j (p+1) d := by
  intro i
  rw [show p+1+24*i=p+24*i+1 by omega]
  apply advance (h i)
  cases i with
  | zero =>
    rw [show slot j 0+523=j by unfold slot;omega,show p+24*0=p by omega]
    exact r
  | succ i =>
    rw [show slot j (i+1)+523=slot j i by unfold slot;omega,
      show p+24*(i+1)=p+24*i+24 by omega]
    exact seam (h i)

theorem Tape.follow (h : Tape x j p d) (r : Quiet x j p t) :
    Tape (frame x t) j (p+t) d := by
  induction t with
  | zero => rwa [origin,Nat.add_zero]
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    exact (ih (fun s a => r s (by omega))).tick (r _ (by omega))

theorem Tape.rest (h : Tape x j 0 d) :
    Tape x (j-523) 24 (fun i => d (i+1)) := by
  intro i
  rw [show slot (j-523) i=slot j (i+1) by unfold slot;omega,
    show 24+24*i=0+24*(i+1) by omega]
  exact h (i+1)

theorem Tape.process {u : Bool} (h : Tape x j 0 d) (r : Entry x j u) :
    Result x (j-523) u (d 0) ∧
    (∀ s≤390,Tape (frame x s) (j-523) (24+s) (fun i => d (i+1))) ∧
    Entry (frame x 390) (j-523) u := by
  have a : Has x (j-523) 523 (tile (d 0) 0) := by
    simpa only [slot,Int.natCast_zero,Int.zero_add,Int.mul_one,Nat.mul_zero,Nat.add_zero] using h 0
  have b : Entry x (j-523+523) u := by rwa [Int.sub_add_cancel]
  obtain ⟨c,y,z⟩ := event a b
  exact ⟨y,fun s hs => h.rest.follow (fun k hk => c k (by omega)),z⟩

end Rule30.Quad.Glider
