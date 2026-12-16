import Rule30.DoubleRelayBobbinTrackLatchDuoShutterGap

/-! One complete forty-command latch cycle occupies 88 commands on
the padded program. Each such cycle supplies a fresh pair. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P v : Word} {H : Prop} {k : Nat}

def pair (P v : Word) (i : Nat) := samples P v true i && samples P v true (i+14)

theorem hit (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    {i : Nat} (e : pair P v i=true) : H := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp e
  exact Shutter.sound h s a b

theorem period (h : Emitter P v H) (q : iterateSource CTS.next (initial P v) k=seed P) :
    pair P v (pos P v (k+20))=true ∧ pos P v (k+60)=pos P v (k+20)+88 := by
  have p : k%8=0 := by rw [←Clock.phase h k,q];rfl
  have fire (i : Nat) : High (initial P v) (k+i) ↔
      i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
    rw [High,Code.plus,q,←high_iff P];rfl
  have a := (Edge.terminal q).1
  have b : Bell.Adj (initial P v) (k+34) (k+40) := by
    refine ⟨a.2.1,(fire 40).mpr (by decide),by omega,?_⟩
    intro j l r
    rw [show j=k+(j-k) by omega,fire]
    omega
  have c : Bell.Adj (initial P v) (k+40) (k+50) := by
    refine ⟨b.2.1,(fire 50).mpr (by decide),by omega,?_⟩
    intro j l r
    rw [show j=k+(j-k) by omega,fire]
    omega
  have d : Bell.Adj (initial P v) (k+50) (k+60) := by
    refine ⟨c.2.1,(fire 60).mpr (by decide),by omega,?_⟩
    intro j l r
    rw [show j=k+(j-k) by omega,fire]
    omega
  have e := (Shutter.length h a).2.mpr ⟨by omega,by omega⟩
  constructor
  · rw [pair,Bool.and_eq_true]
    exact ⟨(receive h true _).mpr ⟨_,a.1,rfl⟩,(receive h true _).mpr ⟨_,a.2.1,by omega⟩⟩
  have z := next_gap b
  have y := next_gap c
  have x := next_gap d
  simp only [pre,post,true_and,if_pos (show 2≤(k+34)%4 by omega),
      if_pos (show (k+40)%4<2 by omega),if_neg (show ¬2≤(k+40)%4 by omega),
      if_neg (show ¬(k+50)%4<2 by omega),if_pos (show 2≤(k+50)%4 by omega),
      if_pos (show (k+60)%4<2 by omega)] at z y x
  omega

theorem train (h : Emitter P v H) (s : ¬H → Edge.Last P v) (cut : Nat) :
    (∃i,cut≤i ∧ ∀n,pair P v (i+88*n)=true) ↔ H := by
  constructor
  · rintro ⟨i,_,g⟩
    exact hit h s (g 0)
  intro u
  obtain ⟨j,e⟩ := h.stable u
  let k (n : Nat) := j+40*(cut+n)
  have f (n : Nat) := period (k:=k n) h (e (cut+n)).1
  have step (n : Nat) : pos P v (k n+20)=pos P v (k 0+20)+88*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show k (n+1)+20=k n+60 by unfold k;omega,(f n).2,ih]
      omega
  refine ⟨pos P v (k 0+20),?_,fun n => ?_⟩
  · have b := bound P v (k 0+20)
    unfold pos k at *
    omega
  rw [←step n]
  exact (f n).1

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
