import Rule30.DoubleRelayBobbinTrackLatchStamp
import Rule30.DoubleRelayBobbinTrackLatchCache

/-! A single small eight-rule table already defeats finite-state
listeners for uniform decimation. No initial delay is removed. Pulse
zero and every Kth launch are retained at their original times. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open HiddenTile.Ivy.Fifo (Word line)
open FiniteDriver Interval
open TrackClock (starts)
set_option Elab.async false

variable {p d h k K : Nat}

theorem cached (w : Word) (live : ∀i,line source w i≠[]) (l : 20≤K) (i : Nat) :
    Cache.hits (fun j => starts source w (K*j)) i=true ↔ Interval.terminal (line source w (K*i)) := by
  have a (j : Nat) :
      decode (starts source w (K*(j+1))-starts source w (K*j))=
        some ((line source w (K*j)).take 20) := by
    have t := decoded_prefix live (by rw [Nat.mul_succ];omega : K*j<K*(j+1)) 0
    rw [Nat.pow_zero,Nat.one_mul,if_pos (by rw [Nat.mul_succ];omega)] at t
    exact t
  have f : Cache.held (fun j => starts source w (K*j)) i=starts source w (K*i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Cache.held,ih,a];rfl
  rw [Cache.hits,f,a]
  exact Cache.short _

theorem answers (b : Bool) : Interval.terminal (answer b).tape ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨by decide,rfl⟩⟩
  have h : (answer true).tape.length=28 := by decide +kernel
  simp [Interval.terminal,h]

theorem date_gap (h d k : Nat) (b : Bool) (K i : Nat) :
    sampleAt h d k K b i+K≤sampleAt h d k K b (i+1) := by
  have c : Strict (dates h d k b) := TrackClock.startsLater _ _
  have u := grow c (K*i) (K*i+K) (by omega)
  rw [Nat.add_sub_cancel_left] at u
  rw [sampleAt,sampleAt,Nat.mul_succ]
  exact u

theorem uniform (m : Machine) (n : Nat) :
    ∃h d k K,n<K ∧ 20≤K ∧
      Same m (sampleAt h d k K true) (sampleAt h d k K false) ∧
      ∀b,(board h d k b).length=40*2^h ∧
        (∀t,line source (board h d k b) t≠[]) ∧
        ((∃t,Triple (initial Pair.payload (pair (2^h) d k b)) t) ↔ b=false) ∧
        (∀i,Cache.hits (sampleAt h d k K b) (i+1)=true ↔ b=false) := by
  let p := common (size m)
  obtain ⟨d,u⟩ := stable p (positive _)
  let k := correction%p
  obtain ⟨h,l,y⟩ := height (d*(k+1))
  obtain ⟨K,z,w⟩ := choose_stride u (200*(2^h-1)+280+size m+n)
  have limit : 20≤K := by omega
  have bound (i : Nat) : 200*(2^h-1)+280≤K*(i+1) := by rw [Nat.mul_succ];omega
  have g (b : Bool) (i : Nat) :
      sampleAt h d k K b i+size m<sampleAt h d k K b (i+1) := by
    have := date_gap h d k b K i
    omega
  refine ⟨h,d,k,K,by omega,limit,?_,?_⟩
  · apply by_residue m (f:=sampleAt h d k K true) (g:=sampleAt h d k K false)
      (original h d k true) (original h d k false) (g true) (g false)
    intro i
    cases i with
    | zero => rw [sampleAt,sampleAt,Nat.mul_zero,original,original]
    | succ i => exact synchronized u l y _ (w i).1 (bound i) (w i).2
  intro b
  refine ⟨?_,nonempty u.pos l b,split_answer u.pos l b,?_⟩
  · rw [board,Weave.length,pair_length u.pos l]
    omega
  intro i
  exact (cached _ (nonempty u.pos l b) limit (i+1)).trans (by
    rw [aligned u.pos l b _ y (w i).1 (bound i),answers])

theorem no_listener (m : Machine) (n : Nat) :
    ¬∀ (w : Word) (K : Nat),w≠[] → n<K →
      (fires m (fun i => starts source (Weave.input w) (K*i)) ↔
        ∃t,Triple (initial Pair.payload w) t) := by
  intro q
  obtain ⟨h,d,k,K,l,_,s,v⟩ := uniform m n
  have r (b : Bool) : fires m (sampleAt h d k K b) ↔ b=false := by
    have ne : pair (2^h) d k b≠[] := by
      intro e
      have t := (v b).1
      rw [board,e,Weave.length,List.length_nil] at t
      have := Nat.two_pow_pos h
      omega
    exact (q _ K ne l).trans (v b).2.2.1
  have z := (r true).mp (s.2.2.mpr ((r false).mpr rfl))
  contradiction

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
