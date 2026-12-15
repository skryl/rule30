import Rule30.DoubleRelayRulerStream

/-!
An earlier start can be forgotten. At any height 2w the exact
program from that entry onward is decoded from the same physical
rows using w as the reference group count. The current rail and
clock recover the height and phase without a history.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap up slots parity span result phase physical Prefix checkpoint)
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (Valid)
open RelayTrack (Matches)

variable {z r : Row} {n w d j : Nat} {u : Bool}

theorem identify (w n : Nat) (p : 0<w) (l : n≤2*w) :
    Stage.Legal w (Stage.locate w n) ∧
    (Stage.locate w n).raw w=.send n (3*w-n) ∧ (Stage.locate w n).left=n := by
  have a : gap 0 w=w := by simp [gap]
  have b : slots 0 w=3*w := by rw [RelayBits.upper,a,span];omega
  obtain ⟨v,h⟩ := physical 0 w (3*w-n) (by omega)
  rw [a] at v h
  rw [Ferry.job,RelayBits.low,if_neg (by omega)]
    at h
  change (phase 0 w (3*w-n)).raw w=.send (slots 0 w-(3*w-n)) (3*w-n-min 0 w) at h
  rw [b,show 3*w-(3*w-n)=n by omega,show 3*w-n-min 0 w=3*w-n by omega] at h
  have m := Stage.recover v
  rw [h,Stage.decode,show (n+(3*w-n))/3=w by omega] at m
  rw [m]
  exact ⟨v,h,by rw [← Stage.raw_size w,h];rfl⟩

theorem begins (h : Prefix w j) : Stage.locate w (2*j)=Stage.entry j := by
  have b := h.bounds
  have a := Stage.recover (Stage.entry_valid h)
  rw [(Stage.entry_later j).raw,Stage.entry_size _ b.1,Stage.decode,
    show (2*j+(span w-2*j))/3=w by unfold span;omega] at a
  exact a

theorem Stream.align (v : Stream n d u z) (p : 0<w) (l : n≤2*w) :
    let a := Stage.locate w n
    ∃ r, Ready r n w a (u ^^ parity a.magnitude) d ∧
      Valid (3*w) (3*w-n) (a.raw w) ∧ z=board r n d := by
  obtain ⟨r,b,rfl⟩ := v
  obtain ⟨k,h,q⟩ := identify w n p l
  refine ⟨r,⟨k,?_⟩,?_,rfl⟩
  · rw [h,level k,q,if_pos l,← Bool.xor_assoc,cancel]
    exact relabel b (by omega) (by omega)
  rw [h,Valid];omega

def height (z : Row) (c : Int) (t : Nat) :=
  if t≤5 then Ferry.level (run z (5-t)) c 5 false
  else if t≤8 ∧ RelayBits.closed (run z (8-t)) c then 0
  else Ferry.level (run z (1040-t)) (c-480) 0 false + 1

theorem Stream.height (v : Stream n d u z) {t : Nat} (l : t≤1040*n+8) (m : t<1040) :
    RelayRuler.height (run z t) (center n d) t=n := by
  obtain ⟨r,a,rfl⟩ := v
  rw [RelayRuler.height]
  split
  · rw [← run_add,show t+(5-t)=5 by omega,a.level 5 (by decide)];rfl
  have e : (t≤8 ∧ RelayBits.closed (run (run (board r n d) t) (8-t)) (center n d)=true) ↔ n=0 := by
    by_cases i : t≤8
    · rw [← run_add,show t+(8-t)=8 by omega,RelayBits.closed,
        show center n d-1=center n d+(-1) by omega,show center n d-8=center n d+(-8) by omega,
        Choice.positioned,Choice.positioned,a.checks.2.2.2.1,a.checks.2.2.2.2.1]
      cases n <;> simp [Ferry.Job.a,Choice.code,i]
    omega
  simp only [e]
  cases n with
  | zero => rw [if_pos rfl]
  | succ n =>
    have b := a.next.level 0 (by decide) false
    rw [run] at b
    rw [if_neg (by omega),← run_add,show t+(1040-t)=1040 by omega,Choice.turn,
      show center (n+1) d-480=center n d by unfold center distance;omega,b]
    rfl

def inspectAs (z : Row) (c : Int) (w t : Nat) :=
  inspect z c (3*w) (3*w-height z c t) t

def currentAs (z : Row) (b w : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspectAs z (6*m-480*((t/1040:Nat):Int)) w (t%1040)

theorem Stream.inspect (v : Stream n d u z) (p : 0<w) (h : n≤2*w)
    {t : Nat} (l : t≤1040*n+8) (m : t<1040) :
    let a := Stage.locate w n
    inspectAs (run z t) (center n d) w t=checkpoint a (u ^^ parity a.magnitude) t := by
  rw [inspectAs,v.height l m]
  obtain ⟨r,a,b,rfl⟩ := v.align p h
  exact a.located b t l m

theorem shifted (x y : Nat) (g : Bool) (h : w≤gap x y) (p : 0<w) (s : n≤2*w)
    {t b : Nat} (l : t≤1040*n+8) (m : t<1040)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := Stage.locate w n
    currentAs (run (rowAt x y g n) t) b w =
      checkpoint a (result x y g ^^ parity a.magnitude) t := by
  have v := stream x y g (by omega) n (by omega)
  have e : Matches mask (up x y) (up y x) g (1040*(slots x y-n)+t) (run (rowAt x y g n) t) := by
    rw [rowAt,← run_add];exact fun _ _ => rfl
  have j : n≤slots x y := by rw [RelayBits.upper,span];omega
  have r := e.recover (by change 1040*(slots x y-n)+t≤1040*slots x y+8;omega)
    (b:=b) (by change tag (extent x y)+_≤_;omega)
  rw [currentAs,r]
  dsimp only
  rw [show (1040*(slots x y-n)+t)/1040=slots x y-n by omega,
    show (1040*(slots x y-n)+t)%1040=t by omega,
    show (6:Int)*↑(RelayTrack.extent mask (up x y) (up y x))-480*↑(slots x y-n:Nat)=
      center n (padding x y) by
        change (6:Int)*↑(distance (slots x y) (padding x y))-480*↑(slots x y-n:Nat)=_
        unfold center distance;omega]
  exact v.inspect p s l m

end Rule30.Two.RelayRuler
