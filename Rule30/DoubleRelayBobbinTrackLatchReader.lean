import Rule30.DoubleRelayBobbinTrackLatchPattern
import Rule30.DoubleRelayBobbinTrackLatchCompiler
import Rule30.DoubleRelayBobbinTrackQuietRetry

/-! A one-bit moving observation of the latch compiler. A command
can take any finite number of retries. After these reads update the
reader, an independent mask may suppress reports to the detector. The
detector uses just the three positive samples, with no phase input. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def source (P : Word) := Weave.program (machine P).compile
def initial (P v : Word) := Weave.start (machine P).compile (false,v)
def read (P v : Word) (retry : Nat → Nat) :=
  Quiet.signal (source P) (Weave.input v).length (Quiet.board (Weave.input v)) retry

def report (bits keep : Nat → Bool) (j : Nat) := bits j && keep j
def Alarm (bits : Nat → Bool) (j : Nat) :=
  bits j=true ∧ bits (j+10)=true ∧ bits (j+20)=true
def Clear (keep : Nat → Bool) (j : Nat) := ∀i,j≤i → i<j+60 → keep i=true
def Fair (keep : Nat → Bool) := ∀n,∃j,n≤j ∧ Clear keep j

theorem report_alarm (bits keep : Nat → Bool) (j : Nat) :
    Alarm (report bits keep) j ↔ Alarm bits j ∧ Alarm keep j := by
  simp only [Alarm,report,Bool.and_eq_true]
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ => ⟨⟨a,c,e⟩,b,d,f⟩,
    fun ⟨⟨a,c,e⟩,b,d,f⟩ => ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩⟩

theorem eventually_clear {keep : Nat → Bool} {t : Nat} (h : ∀i,t≤i → keep i=true) :
    Fair keep := fun n => ⟨t+n,by omega,fun i l _ => h i (by omega)⟩

theorem physical (P v : Word) (retry : Nat → Nat) (j : Nat) :
    read P v retry j=true ↔ High (initial P v) j := by
  rw [read,Quiet.retry_bits]
  change (iterateSource CTS.next (initial P v) j).tape.headD false=true ↔ _
  unfold High
  cases (iterateSource CTS.next (initial P v) j).tape <;> simp

theorem physical_alarm (P v : Word) (retry : Nat → Nat) (j : Nat) :
    Alarm (read P v retry) j ↔ Triple (initial P v) j := by
  rw [Alarm,physical,physical,physical]
  rfl

theorem arrival (P v : Word)
    (h : ∃k,((machine P).state (false,v) k).2.length=1) :
    ∃t,∀ (retry : Nat → Nat) i,
      (read P v retry (t+i)=true ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34) ∧
      (Alarm (read P v retry) (t+i) ↔ i%40=0) := by
  obtain ⟨t,a⟩ := periodic P (false,v) h
  have d : iterateSource CTS.next (initial P v) t=seed P := (a 0).1
  refine ⟨t,fun retry i => ?_⟩
  rw [physical,physical_alarm]
  constructor
  · rw [←high_iff P,High,Code.plus,d];rfl
  rw [←triple_iff P]
  unfold Triple High
  simp only [Nat.add_assoc,Code.plus,d]

variable {α : Type} (a : Alphabet α) (c : Controller α)
def train (w : List α) := read (strip a c) (input a c w)

theorem nonempty (w : List α) (t : Nat) :
    (iterateSource CTS.next (initial (strip a c) (input a c w)) t).tape ≠ [] :=
  forever _ (false,input a c w) (input_nonempty a c w) t

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))

include ne hw safe

theorem exact_train :
    (∃t,∀ (retry : Nat → Nat) i,
      (train a c w retry (t+i)=true ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34) ∧
      (Alarm (train a c w retry) (t+i) ↔ i%40=0)) ↔ Halts (Track.step c) (·=[]) w := by
  rw [←unit_iff a c ne hw safe]
  constructor
  · rintro ⟨t,e⟩
    exact (occurs _ (false,input a c w) (input_nonempty a c w)).mp
      ⟨t+0,(physical_alarm _ _ (fun _ => 0) _).mp ((e (fun _ => 0) 0).2.mpr rfl)⟩
  exact arrival _ _

theorem sound_report (retry : Nat → Nat) (keep : Nat → Bool) (j : Nat)
    (e : Alarm (report (train a c w retry) keep) j) : Halts (Track.step c) (·=[]) w := by
  rw [←unit_iff a c ne hw safe,←occurs _ _ (input_nonempty a c w)]
  exact ⟨j,(physical_alarm _ _ retry _).mp ((report_alarm _ _ _).mp e).1⟩

theorem window (h : Halts (Track.step c) (·=[]) w) :
    ∃t,∀ (retry : Nat → Nat) (keep : Nat → Bool) j,t≤j → Clear keep j →
      ∃i,j≤i ∧ i+20<j+60 ∧ Alarm (report (train a c w retry) keep) i := by
  obtain ⟨t,f⟩ := (exact_train a c ne hw safe).mpr h
  refine ⟨t,fun retry keep j l e => ?_⟩
  obtain ⟨k,u,v,r⟩ := full_window [] (j-t)
  rw [triple_iff] at r
  refine ⟨t+k,by omega,by omega,(report_alarm _ _ _).mpr ⟨(f retry k).2.mpr r,?_⟩⟩
  exact ⟨e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)⟩

theorem detected (retry : Nat → Nat) (keep : Nat → Bool) (g : Fair keep) (n : Nat) :
    (∃j,n≤j ∧ Alarm (report (train a c w retry) keep) j) ↔
      Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨j,_,e⟩
    exact sound_report a c ne hw safe retry keep j e
  intro h
  obtain ⟨t,f⟩ := window a c ne hw safe h
  obtain ⟨j,l,e⟩ := g (t+n)
  obtain ⟨i,u,_,r⟩ := f retry keep j (by omega) e
  exact ⟨i,by omega,r⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch
