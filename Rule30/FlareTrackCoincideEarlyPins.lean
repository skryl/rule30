import Rule30.FlareTrackCoincideEarly

/-! The complemented third pin is read two ticks earlier. A separate set of 24 prefixes forces all three pins low forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

variable {u d : Nat} {A B : Nat → Nat}

def third (x : Row) (m : Nat) := !run x 3 (siteAt m+4)
def code (x : Row) (m : Nat) := (left x m).toNat+2*(middle x m).toNat+4*(third x m).toNat

private theorem contained (h : u.testBit z=true) (e : u &&& d=u) : d.testBit z=true := by
  have a := congrArg (fun v : Nat => v.testBit z) e
  dsimp only at a
  rwa [Nat.testBit_and,h,Bool.true_and] at a

theorem swap (h : Armed x m) (l : left x m=true) (a : middle x m=true) :
    right x m=third x m := by
  let b := run x 3 (siteAt m+4)
  have e := checked (A:=except b) (B:=proves b) (z:=full 16) h
    (contained h.2 (certificate b))
  have f : ∀i<11,¬present x m i (except b i) := by
    intro i _
    rcases (by omega : i=0 ∨ i=1 ∨ i=3 ∨ i≠0 ∧ i≠1 ∧ i≠3) with rfl|rfl|rfl|q
    · rw [except,if_pos rfl,atBit _ (by decide)]
      change left x m≠false
      simp [l]
    · rw [except,if_neg (by decide),if_pos rfl,atBit _ (by decide)]
      change middle x m≠false
      simp [a]
    · rw [except,if_neg (by decide),if_neg (by decide),if_pos rfl,atBit _ (by decide)]
      change b≠(!b)
      cases b <;> decide
    simp [except,q.1,q.2.1,q.2.2,present]
  have u := (e f).2 5 (by decide)
  rw [proves,if_pos rfl,atBit _ (by decide)] at u
  exact u

theorem fires (h : Armed x m) : high x m ↔ code x m=7 := by
  have f : ∀a b c : Bool, a=true ∧ b=true ∧ c=true ↔
      a.toNat+2*b.toNat+4*c.toNat=7 := by decide
  rw [code,←f,high]
  constructor
  · rintro ⟨l,a,c⟩;exact ⟨l,a,(swap h l a).symm.trans c⟩
  rintro ⟨l,a,c⟩;exact ⟨l,a,(swap h l a).trans c⟩

def held : Nat := ([0x3a7,0x5a7,0x15a7,0x25a7,0x33a7,0x35a7,0x45a7,0x55a7,
  0x63a7,0x73a7,0x75a7,0x83a7,0x85a7,0x95a7,0xa5a7,0xb3a7,
  0xb5a7,0xc3a7,0xc5a7,0xd5a7,0xe3a7,0xe5a7,0xf3a7,0xf5a7] : List Nat).foldr (fun z a => 2^z ||| a) 0

def lows (t : Nat) :=
  if t=0 then polarity 6 false else if t=1 then polarity 6 false else
  if t=3 then polarity 4 true else full 16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem closed : held &&& pull (fun _ => 0) lows held 11=held := by decide +kernel

def Locked (x : Row) (m : Nat) := Armed x m ∧ present x m 0 held

theorem forever (h : Locked x m) : code x m=0 ∧ Locked (run x 11) m := by
  obtain ⟨g,y⟩ := checked (A:=fun _ => 0) (B:=lows) (z:=held) h.1
    (contained h.2 closed) (by simp [present])
  have l := y 0 (by decide)
  have a := y 1 (by decide)
  have b := y 3 (by decide)
  rw [lows,if_pos rfl,atBit _ (by decide)] at l
  rw [lows,if_neg (by decide),if_pos rfl,atBit _ (by decide)] at a
  rw [lows,if_neg (by decide),if_neg (by decide),if_pos rfl,atBit _ (by decide)] at b
  change left x m=false at l
  change middle x m=false at a
  change run x 3 (siteAt m+4)=true at b
  refine ⟨?_,reset h.1 (by rw [high,l];simp),g⟩
  rw [code,l,a,third,b]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
