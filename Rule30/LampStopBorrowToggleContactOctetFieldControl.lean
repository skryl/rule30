import Rule30.LampStopBorrowToggleContactOctetFieldWire

/-!
A raw program selects the long period of the last register. Neither
the old data nor the rest of the western input is restricted. Four
independent control bits at 4, 6, 7 and 8 give a NOR-controlled toggle
when site 3 is zero. An additional data bit at 5 remains free.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control
open Ruler (frame)
open Packet (Has evolve agree)
set_option Elab.async false
set_option maxHeartbeats 34000000
set_option maxRecDepth 9500

def cycle := 196608
def Ready (x : Row) := ∀i,9≤i → x i=Endless.stock i
def select (x : Row) :=
  !x 8 && (x 6 == x 7) && (if x 6 then x 3 else x 3 == x 4)
def choose (z : Nat) :=
  !z.testBit 8 && (z.testBit 6 == z.testBit 7) &&
    (if z.testBit 6 then z.testBit 3 else z.testBit 3 == z.testBit 4)
def enabled (z : Nat) := (0x9500a90000000000 : Nat).testBit ((z >>> 3)%64)
def decode (z : Nat) : Reg :=
  ⟨⟨(4*(z.testBit 4).toNat+2*(z.testBit 5).toNat+(z.testBit 7).toNat)%8,by omega⟩,
    ⟨(2*(z.testBit 2).toNat+(z.testBit 3).toNat)%4,by omega⟩,
    ⟨(2*(z.testBit 0).toNat+(z.testBit 1).toNat)%4,by omega⟩⟩

private def upper := 0x4f3de4f3de4f3de4f3de4f3de4f3de4f3dfcf7f3de4f793cf793de4f78b8f0ee9e0c7a3db14e9c1e2b200
private def image (z : Nat) := (evolve (upper+z) 157)%512
private theorem loading : ∀i:Fin 314,upper.testBit (9+i.val)=Endless.stock (9+↑i.val) := by
  decide +kernel

private theorem decoded : ∀a : Fin 512,
    let z := image a.val
    let p := decode z
    let b := z.testBit 8
    let d := z.testBit 6
    p.bits b d=z ∧ enabled z=choose a.val := by decide +kernel

private theorem selected : ∀b d : Bool,∀q : Data,∀s u : Acc,
    let p : Reg := ⟨q,s,u⟩
    let z := p.bits b d
    (go b d p 16).bits b d=(z ^^^ (enabled z).toNat) := by
  decide +kernel

def Change (x y : Row) (a : Bool) :=
  y 0=(x 0 ^^ a) ∧ ∀i,0<i → y i=x i

variable {x y : Row} {a b d : Bool} {p : Reg} {k : Nat}

theorem Change.later (h : Change x y a) (t : Nat) : Change (frame x t) (frame y t) a := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact h
  | succ t ih =>
    constructor
    · rw [HiddenTile.advance,HiddenTile.advance x,ih.1,ih.2 _ (by omega),
        ih.2 _ (by omega),localRule,localRule]
      exact (by decide : ∀r s t : Bool,(r ^^ s ^^ t)=(r ^^ t ^^ s)) _ _ _
    intro i l
    rw [HiddenTile.advance,HiddenTile.advance x,ih.2 i l,
      ih.2 _ (by omega),ih.2 _ (by omega)]

theorem Change.earlier (h : Change (frame x k) (frame y k) a)
    (g : ∀i,9≤i → y i=x i) : Change x y a := by
  have east : ∀i,0<i → y i=x i := by
    intro i l
    by_cases e : y=x
    · rw [e]
    obtain ⟨j,u⟩ := exists_rightmost (r:=8) e (fun r b=>g r (by omega))
    by_cases m : 0<j
    · exact False.elim ((Ruler.front u k).1 (h.2 j m))
    exact u.2 _ (by omega)
  have z : Change x y (x 0 ^^ y 0) := ⟨by cases x 0 <;> cases y 0 <;> rfl,east⟩
  have c := (z.later k).1
  rw [h.1] at c
  exact ⟨(by decide : ∀f g h v : Bool,(f ^^ v)=(f ^^ (g ^^ h)) → h=(g ^^ v))
    _ _ _ _ c,east⟩

theorem Ready.returned (h : Ready x) (k : Nat) (i : Int) (l : 9≤i) :
    frame x (12288*k) i=x i := by
  have e : ∀r,9≤r → x r=source false r := by
    intro r a
    rw [h _ a,source,if_neg (by omega)]
  rw [Ruler.same e _ _ l,reset _ _ _ l,e _ l]

theorem Ready.clock (h : Ready x) :
    Aligned (frame x 157) (fun _=>false) false false 0 := by
  intro i l
  have e : ∀r,9≤r → x r=source false r := by
    intro r a
    rw [h _ a,source,if_neg (by omega)]
  rw [Ruler.same e _ _ l]
  exact aligned false i l

theorem launch (h : Ready x) (s : Has x 0 9 k) (l : k<512) :
    let z := image k
    let p := decode z
    let b := z.testBit 8
    let d := z.testBit 6
    Has (frame x 157) 0 9 (p.bits b d) ∧ enabled (p.bits b d)=select x := by
  have a : Has x (0+↑(9:Nat)) 314 (upper >>> 9) := by
    intro i m
    rw [Nat.testBit_shiftRight]
    have w := loading ⟨i,m⟩
    dsimp only at w
    rw [w,h _ (by omega)]
    rfl
  have e : Plan.Packed.join 1 9 k (upper >>> 9)=upper+k :=
    (by decide +kernel : ∀i : Fin 512,
      Plan.Packed.join 1 9 i.val (upper >>> 9)=upper+i.val) ⟨k,l⟩
  have all := s.append a
  rw [e] at all
  have g := Dial.advance (b:=9) all 157 (by decide)
  obtain ⟨w,u⟩ := decoded ⟨k,l⟩
  dsimp only at w u ⊢
  rw [w,u]
  constructor
  · intro i m
    rw [image,show 512=2^9 by rfl,Nat.testBit_mod_two_pow,decide_eq_true m,Bool.true_and,
      g _ m]
  rw [choose,s 8 (by decide),s 6 (by decide),s 7 (by decide),
    s 3 (by decide),s 4 (by decide)]
  rfl

theorem toggled (h : Aligned x (fun _=>false) false false 0)
    (b d : Bool) (p : Reg) (s : Has x 0 9 (p.bits b d))
    (g : ∀i,9≤i → frame x cycle i=x i) :
    Change x (frame x cycle) (enabled (p.bits b d)) := by
  have u := (h.future s 16).2
  have a : (go b d p 16).bits b d=(p.bits b d ^^^ (enabled (p.bits b d)).toNat) :=
    selected b d p.q p.s p.u
  rw [a,show 12288*16=cycle by rfl] at u
  constructor
  · have v := u 0 (by decide)
    rw [Nat.testBit_xor,s _ (by decide),Nat.testBit_bool_to_nat] at v
    exact v.symm
  intro i l
  by_cases z : 9≤i
  · exact g i z
  have v := u i.toNat (by omega)
  rw [Nat.testBit_xor,s _ (by omega),Nat.testBit_bool_to_nat,
    show 0+↑i.toNat=i by omega] at v
  simpa [show i.toNat≠0 by omega] using v.symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control
