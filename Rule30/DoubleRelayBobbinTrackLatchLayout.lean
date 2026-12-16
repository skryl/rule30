import Rule30.DoubleRelayBobbinTrackGrowth

/-! Two extra addresses reserve a leading frame and filler frames.
Every command sees them on its entry lane. The leading frame absorbs
one bit written independently of all the selected payload bits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

def enlarge : Alphabet α := {a with n:=a.n+1,bound:=fun x => Nat.lt_succ_of_lt (a.bound x)}
def port (z : Bool) := 3*a.n+3+z.toNat
abbrev Symbol (α : Type) := Sum Bool (Sym α)
def address : Symbol α → Nat := Sum.elim (port a) (enlarge a).place
def inlet (l : Lane) : Prop := l=.even ∨ l=.before ∨ l=.stop
def sites : List (Lane × Symbol α) :=
  [(Lane.even,Sum.inl false),(.even,.inl true),(.before,.inl false),
    (.before,.inl true),(.stop,.inl false),(.stop,.inl true)] ++
  ((enlarge a).slots c).map (fun p => (p.1,Sum.inr p.2))

def headBlock (z : Bool) (P : Word) := frame P (port a z) (16*(enlarge a).B)
def lead (z : Bool) := (headBlock a z [true]).drop (!z).toNat
def finish := headBlock a true [true]
def tailCount (l : Lane) := 16*(enlarge a).B/l.stride (enlarge a).B

def fillCount (l : Lane) (z : Bool) :=
  (enlarge a).room c l + tailCount a l - (lead a z).length - (finish a).length

def headData (l : Lane) (z : Bool) :=
  if live l then trim 0 (tailCount a l) ((enlarge a).room c l) (lead a z) (finish a)
  else Z ((enlarge a).room c l)

def layout : Layout (Symbol α) :=
  ⟨(enlarge a).B,(enlarge a).size c,sites a c,address a,
    fun l => Sum.elim (headData a c l) ((enlarge a).payload c l)⟩

def bank := (layout a c).program

theorem port_inside (z : Bool) : port a z<(enlarge a).B/2 := by
  have t : 3*(enlarge a).n+2<(enlarge a).B/2 := by rw [(enlarge a).half];exact Nat.lt_log2_self
  change 3*(a.n+1)+2<(enlarge a).B/2 at t
  cases z <;> simp [port] <;> omega

theorem port_positive (z : Bool) : 3≤port a z := by simp [port];omega

theorem port_unused (s : Sym α) (z : Bool) : (enlarge a).place s<port a z := by
  have t := a.upper s
  have p : (enlarge a).place s=a.place s := by cases s <;> rfl
  rw [p,port];omega

theorem inside (s : Symbol α) : address a s<(enlarge a).B/2 := by
  cases s with
  | inl z => exact port_inside a z
  | inr s => exact (enlarge a).inside s

theorem injective (s t : Symbol α) (h : address a s=address a t) : s=t := by
  cases s <;> cases t
  case inl.inl z y => cases z <;> cases y <;> first | rfl | simp [address,port] at h <;> omega
  case inl.inr z y => exact False.elim ((Nat.ne_of_lt (port_unused a y z)) h.symm)
  case inr.inl y z => exact False.elim ((Nat.ne_of_lt (port_unused a y z)) h)
  case inr.inr s t => rw [(enlarge a).injective s t h]

theorem head_site (l : Lane) (z : Bool) :
    (l,Sum.inl z)∈sites a c ↔ inlet l := by
  cases z <;> simp [sites,inlet,List.mem_map]

theorem body_site (l : Lane) (s : Sym α) :
    (l,Sum.inr s)∈sites a c ↔ (l,s)∈(enlarge a).slots c := by
  simp [sites,List.mem_map]

theorem lead_length (z : Bool) : (lead a z).length=1+16*(enlarge a).B-(!z).toNat := by
  have e := port_inside a z
  rw [lead,List.length_drop,headBlock,frame_length _ (by omega)]
  rfl

theorem finish_length : (finish a).length=1+16*(enlarge a).B := by
  have e := port_inside a true
  rw [finish,headBlock,frame_length _ (by omega)]
  rfl

theorem room (l : Lane) (z : Bool) :
    (lead a z).length+(finish a).length≤(enlarge a).room c l := by
  apply Nat.le_trans _ ((enlarge a).min_room c l)
  rw [lead_length,finish_length]
  have t := (enlarge a).capacity_min c
  omega

theorem back (l : Lane) : Z (tailCount a l) <:+ finish a := by
  have e := port_inside a true
  have b := (enlarge a).base
  apply frame_right
  have y : tailCount a l < 9 := by
    rw [tailCount,Nat.div_lt_iff_lt_mul (l.positive b)]
    cases l <;> simp only [Lane.stride] <;> omega
  omega

theorem head_length (l : Lane) (z : Bool) :
    (headData a c l z).length=(enlarge a).size c/l.stride (enlarge a).B := by
  rw [headData]
  split
  · exact trim_length (Nat.zero_le _)
      (by simpa only [Z_length] using (back a l).length_le) (room a c l z)
  exact Z_length _

theorem sound : (layout a c).Sound := by
  refine ⟨(enlarge a).base,fun _ s _ => inside a s,injective a,(enlarge a).size_dvd c,?_,?_⟩
  · intro l s h
    cases s with
    | inl z => exact head_length a c l z
    | inr s => exact (enlarge a).payload_length c ((body_site a c _ _).mp h)
  intro s p q
  cases s with
  | inl z =>
    have f := (head_site a c _ _).mp p
    simp [inlet] at f
  | inr s => exact ((enlarge a).sound c).overlap s ((body_site a c _ _).mp p) ((body_site a c _ _).mp q)

theorem bank_length : (bank a c).length=(enlarge a).size c := (layout a c).program_length

theorem head_read {l : Lane} (i : inlet l) (z : Bool) :
    pick (l.stride (enlarge a).B) (l.addr (enlarge a).B (port a z)) (bank a c)=headData a c l z :=
  (sound a c).pick ((head_site a c l z).mpr i)

theorem body_read {l : Lane} {s : Sym α} (h : ok c l s=true) :
    pick (l.stride (enlarge a).B) (l.addr (enlarge a).B ((enlarge a).place s)) (bank a c)=(enlarge a).payload c l s :=
  (sound a c).pick ((body_site a c l s).mpr (((enlarge a).mem_slots c l s).mpr h))

end Rule30.DoubleRelay.Bobbin.Track.Latch
