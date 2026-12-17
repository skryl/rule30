import Rule30.TrackFlagSlateCalendar

/-! Equality to an arbitrary raw integer, with no premise that
it is a valid word. One extra octal digit rules out any longer
tape with the same low digits. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Queue (panel body)
open Pulse (Word)
open Ruler (frame)
open TrackPairRead (size)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {e n : Nat} {w : Word}

theorem zeros (w : Word) (h : body w%8^(n+1)<8^n) : w.length≤n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons b w =>
      change body (b::w)%8<1 at h
      rw [body] at h
      cases b <;> simp at h <;> omega
  | succ n ih =>
    cases w with
    | nil => exact Nat.zero_le _
    | cons b w =>
      have a : body (b::w)%8^(n+1+1)/8<8^n :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [←Nat.pow_succ])
      rw [Nat.pow_succ',Nat.mod_mul_right_div_self,
        show body (b::w)/8=body w by rw [body];cases b <;> simp <;> omega] at a
      exact Nat.succ_le_succ (ih _ a)

theorem raw (w : Word) {y : Nat} (h : body w%2^(3*n+3)=y) (l : y<Slate.radix n) :
    y=body w := by
  rw [show 3*n+3=3*(n+1) by omega,Nat.pow_mul,show (2:Nat)^3=8 by rfl] at h
  have a : body w%8^(n+1)<8^n := h.symm ▸ l
  have b : body w<8^(n+1) := Slate.fits.mpr (Nat.le_succ_of_le (zeros w a))
  exact h.symm.trans (Nat.mod_eq_of_lt b)

theorem exact (g : valid p e)
    (h : 2^(3*Slate.side e+3) ∣ index p w e) : wins w e := by
  let m := 2^(3*Slate.side e+3)
  have d : m ∣ 3*cycle e :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow _ (Slate.enough g)) _
  have k : Slate.ask e<m := by
    have y := Slate.low e
    rw [Slate.power] at y
    exact Nat.lt_of_lt_of_le y (Nat.pow_le_pow_right (by decide) (by omega : 3*Slate.side e≤3*Slate.side e+3))
  have a := congrArg (·%m) (equation g w)
  dsimp only at a
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt k,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd d,Nat.zero_add,Nat.mod_mod] at a
  exact raw w a.symm (Slate.low e)

theorem untouched (g : valid p e) (h : wins w e) :
    ∀i,ray e-1≤i → frame ((Queue.code p).row w) (date p e) i=frame (panel p).e.seed 1 i := by
  intro i y
  let q := panel p
  have k := TrackPairRead.Serial.deep q (exponent e)
  have a : q.source=(-2:Int) := rfl
  have l : q.tap (exponent e)<i := by unfold ray depth duration at y;unfold exponent at k ⊢;omega
  have v := q.periodic 0 (exponent e) 3 i l
  rw [Nat.zero_add,Nat.mul_comm _ 3,q.fromSeed 0,Nat.mul_zero,Nat.zero_add] at v
  rw [snapshot,winning g h]
  exact v

theorem far (g : valid p e) :
    ray e≤(panel p).tap (3*Slate.side e+3) := by
  let n := 3*Slate.side e
  have h := TrackPairRead.far (panel p) (n+1) 2 (by decide)
  have a : size (panel p) (n+1)=2*size (panel p) n := by
    unfold size
    rw [show n+1+2=n+2+1 by omega,Nat.pow_succ]
    ac_rfl
  have k : size (panel p) n<e := Slate.scale g
  have l : (panel p).source=(-2:Int) := rfl
  rw [a,show n+1+2=3*Slate.side e+3 from rfl] at h
  unfold ray depth duration
  omega

theorem recognized (g : valid p e)
    (h : clear ((Queue.code p).row w) (date p e) (ray e) (duration e)) :
    wins w e := by
  have a : (panel p).source=(-2:Int) := rfl
  have m := marker p w e
  unfold clear at h
  rw [snapshot] at h m
  apply exact g
  apply ((panel p).reset _ _).mp
  apply ((panel p).blank _ _).mpr
  have f : ray e+2*↑(duration e)=(panel p).source := by unfold ray depth;omega
  rw [f] at m
  refine ⟨m,?_⟩
  intro i l u
  have b := far g
  exact h i (by omega) (by omega)

theorem seed (g : valid p e) (h : wins w e) :
    ∀i,ray e-1≤i → frame ((Queue.code p).row w) (date p e-1) i=(panel p).e.seed i := by
  have y := age p e
  apply previous (k:=Queue.stop p)
  · rw [Nat.sub_add_cancel (by omega : 1≤date p e)]
    exact untouched g h
  intro i a
  have k : (panel p).e.seed i=false := HeadSplit.above _ _ _ a
  rw [k,Queue.encoded]
  exact (Pulse.dark (j:=Queue.stop p) (fun k l => Queue.outside p w k (.inr l)) _).2 i a

theorem filled (a : Starts p) (g : valid p e) (h : wins w e)
    (r : Int) (lo : ray e-1≤r) (u : r<0) :
    frame ((Queue.code p).row w) (date p e-2) r=true := by
  let x := (Queue.code p).row w
  let t := date p e-2
  have y := age p e
  have f : t+1=date p e-1 := by unfold t;omega
  let n := (-1-r).toNat
  have j : r+↑n= -1 := by unfold n;omega
  have low : ∀i,r≤i → i≤r+↑n → frame x (t+1) i=false := by
    intro i l u
    rw [f,seed g h i (by omega),west _ _ (by omega)]
  have z : ray e≤ -2 := by unfold ray;omega
  have v : frame x (t+1) 0=true := by rw [f,seed g h 0 (by omega),origin]
  have u : frame x (t+1) 1=false := by rw [f,seed g h 1 (by omega)];exact Glide.lead a 0 (by decide)
  cases b : frame x t r with
  | true => rfl
  | false =>
    have c := cover n b low
    have d : frame x t 0=false := c 0 (by omega) (by omega)
    have k : frame x t 1=false := c 1 (by omega) (by omega)
    rw [update,d,show (0:Int)+1=1 by rfl,k] at v
    have m : frame x t 2=true := by simpa [localRule] using v
    rw [update,k,show (1:Int)+1=2 by rfl,m] at u
    contradiction

end Rule30.TrackFlag.Walk.Feed
