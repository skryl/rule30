import Rule30.DoubleRelayBobbinTrackAlphabet
import Rule30.DoubleRelayBobbinTrackLayout
import Rule30.DoubleRelayBobbinTrackParts

/-! The table size is computed from finite local outputs. In a short
frame a single high stands for the entire substitution word. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open HiddenTile.Ivy.Fifo (Word)
open scoped List
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

def block (P : Word) (s : Sym α) := frame P (a.place s) (width c a.B s)
def tape (P : Word) (v : List (Sym α)) := v.flatMap (a.block c P)

def left (l : Lane) (s : Sym α) := a.block c [true] (parts c l s).1
def right (l : Lane) (s : Sym α) := a.tape c [true] (parts c l s).2
def demand (p : Lane × Sym α) :=
  (a.left c p.1 p.2).length + (a.right c p.1 p.2).length
def capacity := ((a.slots c).map (a.demand c)).foldr max 1
def size := 16*a.B*a.capacity c
def room (l : Lane) := a.size c / l.stride a.B

def front (l : Lane) (s : Sym α) :=
  (a.place s+l.stride a.B-1-l.offset a.B)/l.stride a.B
def back (l : Lane) (s : Sym α) :=
  (width c a.B s-a.place s+l.stride a.B-1-l.addr a.B (a.place s))/l.stride a.B

def extra (l : Lane) (s : Sym α) :=
  match s with
  | .junk => a.room c l
  | _ => a.room c l + a.front l s + a.back c l s -
      (a.left c l s).length - (a.right c l s).length

def payload (l : Lane) (s : Sym α) : Word :=
  if live l then
    match s with
    | .junk => List.replicate (a.room c l) true
    | _ => trim (a.front l s) (a.back c l s) (a.room c l) (a.left c l s) (a.right c l s)
  else Z (a.room c l)

def layout : Layout (Sym α) := ⟨a.B,a.size c,a.slots c,a.place,a.payload c⟩
def program := (a.layout c).program

theorem block_length (P : Word) (s : Sym α) :
    (a.block c P s).length=P.length+width c a.B s := by
  apply frame_length
  by_cases g : s=.junk
  · subst s;exact Nat.le_refl 0
  have := a.inside s
  have := width_lo c a.B g
  omega

theorem block_junk (P : Word) : a.block c P .junk=P := by
  simp [block,frame,place,width,Z]

theorem size_dvd : 16*a.B ∣ a.size c := Nat.dvd_mul_right _ _

theorem program_length : (a.program c).length=a.size c :=
  (a.layout c).program_length

theorem fold_high {x : Nat} {xs : List Nat} (e : x∈xs) : x≤xs.foldr max 1 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp e with rfl|h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem fit {l : Lane} {s : Sym α} (e : (l,s)∈a.slots c) :
    (a.left c l s).length + (a.right c l s).length ≤ a.room c l := by
  have f : a.demand c (l,s) ≤ a.capacity c :=
    fold_high (List.mem_map.mpr ⟨(l,s),e,rfl⟩)
  apply Nat.le_trans f
  rw [room,Nat.le_div_iff_mul_le (l.positive a.base),size,Nat.mul_comm]
  have d : l.stride a.B ≤ 16*a.B := by cases l <;> simp only [Lane.stride] <;> omega
  exact Nat.mul_le_mul_right _ d

theorem left_guard (l : Lane) (s : Sym α) :
    Z (a.front l s) <+: a.left c l s :=
  frame_left _ (Nat.le_trans (l.leftSlots a.base (a.inside s))
    (a.positive (parts_left c l s)))

theorem right_guard {l : Lane} {s : Sym α} (hs : s≠.junk) (hl : live l=true) :
    Z (a.back c l s) <:+ a.right c l s := by
  have t : a.back c l s ≤ 3 :=
    l.rightSlots a.base (a.inside s) (width_lo c _ hs) (width_hi c _ _)
      (by intro e;subst l;contradiction) (by intro e;subst l;contradiction)
  obtain ⟨v,y,h,g⟩ := parts_right c l s
  rw [right,tape,h,List.flatMap_append,List.flatMap_singleton]
  have lead := a.inside y
  have wide := width_lo c a.B g
  have two := a.base
  have q : Z (a.back c l s) <:+ a.block c [true] y := frame_right _ (by omega)
  exact q.trans (List.suffix_append _ _)

theorem trimmed {l : Lane} {s : Sym α} (hs : s≠.junk) (hl : live l=true) :
    a.payload c l s =
      trim (a.front l s) (a.back c l s) (a.room c l) (a.left c l s) (a.right c l s) := by
  cases s <;> first | contradiction | simp [payload,hl]

theorem payload_length {l : Lane} {s : Sym α} (e : (l,s)∈a.slots c) :
    (a.payload c l s).length=a.room c l := by
  by_cases t : live l=true
  · by_cases h : s=.junk
    · subst s;simp [payload,t]
    rw [a.trimmed c h t]
    apply trim_length _ _ (a.fit c e)
    · simpa only [Z_length] using (a.left_guard c l s).length_le
    · simpa only [Z_length] using (a.right_guard c h t).length_le
  simp [payload,t]

theorem sound : (a.layout c).Sound := by
  refine ⟨a.base,fun _ s _ => a.inside s,a.injective,a.size_dvd c,
    fun _ _ h => a.payload_length c h,?_⟩
  intro s x y
  have d := ok_overlap ((a.mem_slots c .odd s).mp x) ((a.mem_slots c .before s).mp y)
  subst s
  exact ⟨rfl,rfl⟩

theorem read {l : Lane} {s : Sym α} (d : ok c l s=true) :
    pick (l.stride a.B) (l.addr a.B (a.place s)) (a.program c)=a.payload c l s :=
  (a.sound c).pick ((a.mem_slots c l s).mpr d)

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
