import Rule30.WatchHeadCanalForkResult

/-! One common western preparation for a whole family of finite upper
words. The target need only be checked on one period and a packed
translation. No program bit or tape symbol enters the western part. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Fast (Top)
open Compass.Pulse (Word)
open Packet
open Lane.Slice

structure Release where
  T : Nat
  phase : Nat
  span : Nat
  extra : Nat
  initial : Nat
  target : Nat
  small : phase ≤ 12
  long : 861 ≤ span
  room : span ≤ 2*T
  cone : Across initial T (span+extra) target
  periodic : (target >>> 533)%2^(span-533)=target%2^(span-533)
  onePeriod : ∀ i : Fin 533, target.testBit i.val=ground phase ((span-1-i.val)%533)

namespace Release

variable (r : Release) (n : Nat)

def distance := r.T+26-r.phase
def station := site (r.distance+n)
def endAt := r.station n+1-↑r.span
def start := r.endAt n-↑r.T
def root := r.start n+↑(2*r.T:Nat)
def offset := 41*r.distance+r.T-r.span
def cap := r.target >>> r.span
def width := r.span+r.extra
def sky : Row := fun i => r.initial.testBit (i-r.start n).toNat

def setup :=
  Latch.fit (r.sky n) r.T (r.station n+↑r.extra) (lay (r.station n) r.phase r.cap)

def place (a : Nat) : Row :=
  fun i => if r.root n≤i then a.testBit (i-r.root n).toNat else r.setup n i

theorem location : r.root n=site n+1+↑r.offset := by
  have := r.small
  have := r.room
  unfold root start endAt station offset distance site
  omega

theorem date : r.start n+↑r.T=r.endAt n := by unfold start;omega

theorem exposed (a : Nat) : Top (r.place n a) (r.root n) a := by
  intro i
  rw [place,if_pos (by omega),show (r.root n+↑i-r.root n).toNat=i by omega]

theorem western (a : Nat) (i : Int) (h : i<r.root n) :
    r.place n a i=r.setup n i := by rw [place,if_neg (by omega)]

theorem high (i : Nat) :
    r.setup n (r.start n+↑r.width+↑i)=r.initial.testBit (r.width+i) := by
  have h := (Latch.fitted (r.sky n) r.T (r.station n+↑r.extra) (lay (r.station n) r.phase r.cap)).2
    0 (by omega) (r.start n+↑r.width+↑i) (by unfold start endAt width;omega)
  rw [run,run] at h
  rw [setup,h,sky,show (r.start n+↑r.width+↑i-r.start n).toNat=r.width+i by omega]

theorem landing (i : Int) (l : i≤r.station n+↑r.extra) :
    run (r.setup n) r.T i=lay (r.station n) r.phase r.cap i := by
  rw [setup,(Latch.fitted _ _ _ _).1]
  exact if_pos l

theorem active : Lower (run (r.setup n) r.T) (r.station n) r.phase := by
  intro i
  rw [landing _ _ _ (by omega),lower]

theorem rear : Lower (run (r.setup n) r.T) (Latch.origin r.T n) 8 := by
  have := r.small
  have h := Fork.westward (r.active n) (21-r.phase)
  rw [show r.station n-41*↑(21-r.phase:Nat)=Latch.origin r.T n by
    unfold station distance Latch.origin Latch.distance site;omega,
    show r.phase+(21-r.phase)=21 by omega] at h
  exact h.phase (by decide)

theorem bottom (a : Nat) : Lower (r.place n a) (site n) 0 := by
  intro i
  rw [western _ _ _ _ (by rw [r.location];omega)]
  exact Latch.initial (r.rear n) i

def code (m : Nat) (f : Word → Nat) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := site n+1
  data w := List.ofFn fun i : Fin (r.offset+m) => r.place n (f w) (site n+1+↑i.val)

theorem installed (m : Nat) (f : Word → Nat) (w : Word) (size : f w<2^m) :
    (r.code n m f).row w=r.place n (f w) := by
  have h := r.location n
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases e : i≤site n
  · rw [if_pos (by omega),wall_read]
    have p := r.bottom n (f w) (site n+1-i-1).toNat
    rw [show site n-↑(site n+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show site n+1+↑(i-(site n+1)).toNat=i by omega]
  rename_i u
  simp only [List.length_ofFn] at u ⊢
  have p := r.exposed n (f w) (i-r.root n).toNat
  rw [show r.root n+↑(i-r.root n).toNat=i by omega,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_right (by decide) (by omega)))] at p
  rw [p]
  simp [Period.read]

private theorem reduce {a w p : Nat} (l : 0<p)
    (e : (a >>> p)%2^(w-p)=a%2^(w-p)) (i : Nat) (h : i<w) :
    a.testBit i=a.testBit (i%p) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<p
    · rw [Nat.mod_eq_of_lt k]
    have q := congrArg (fun x => Nat.testBit x (i-p)) e
    dsimp only at q
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : i-p<w-p),Bool.true_and,Bool.true_and,
      Nat.testBit_shiftRight,show p+(i-p)=i by omega] at q
    exact q.trans ((ih _ (by omega : i-p<i) (by omega)).trans
      (congrArg _ (Nat.mod_eq_sub_mod (by omega : p≤i)).symm))

theorem outputAt (i : Nat) (l : i<r.span) :
    r.target.testBit i=ground r.phase (r.span-1-i) := by
  have := r.long
  rw [reduce (by decide) r.periodic _ l,r.onePeriod ⟨i%533,by omega⟩]
  dsimp only
  rw [show (r.span-1-i%533)%533=(r.span-1-i)%533 by omega,Canal.period]

theorem aligned : Has (run (r.setup n) r.T) (r.endAt n) r.width r.target := by
  intro i l
  unfold width at l
  by_cases w : i<r.span
  · rw [r.outputAt _ w,show r.endAt n+↑i=r.station n-↑(r.span-1-i:Nat) by unfold endAt;omega]
    exact (r.active n _).symm
  rw [show r.endAt n+↑i=r.station n+1+↑(i-r.span:Nat) by unfold endAt;omega,
    landing _ _ _ (by omega),upper,cap,Nat.testBit_shiftRight,show r.span+(i-r.span)=i by omega]

theorem recovered : Top (r.setup n) (r.start n) r.initial := by
  have h : Has (r.setup n) (r.start n) (r.width+2*r.T) r.initial := by
    apply recover r.cone (fun i _ => (r.high n i).symm)
    rw [r.date]
    exact r.aligned n
  intro i
  by_cases e : i<r.width
  · exact (h i (by omega)).symm
  have q := r.high n (i-r.width)
  rw [show r.width+(i-r.width)=i by omega,
    show r.start n+↑r.width+↑(i-r.width:Nat)=r.start n+↑i by omega] at q
  exact q

def whole (a : Nat) := 2^(2*r.T)*a+r.initial%2^(2*r.T)

theorem allBits (a : Nat) : Top (r.place n a) (r.start n) (r.whole a) := by
  intro i
  rw [whole,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · rename_i h
    rw [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,
      western _ _ _ _ (by unfold root;omega),r.recovered]
  rw [show r.start n+↑i=r.root n+↑(i-2*r.T:Nat) by unfold root;omega,r.exposed]

end Release
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
