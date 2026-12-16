import Rule30.CompassQueueFlareReelSerialSignal

/-!
The existing Reel tape and timing observer sees exactly the prefix of the serial input that
has been physically received. It is never given the control bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t m k s p : Nat} {x : Int} {b : Bool}

theorem size (v : Word) (p : Nat) : (present v p).length=v.length := by simp [present]

theorem done (h : 2*v.length≤p+1) : present v p=v := by
  apply List.ext_getElem
  · rw [size]
  intro i a c
  simp only [present,List.getElem_ofFn,decide_eq_true (by omega : v.length+i≤p),Bool.true_and]

theorem blank_at (h : p<v.length) : present v p=blank v.length := by
  apply List.ext_getElem
  · simp [present,blank]
  intro i a c
  simp [present,blank,show ¬v.length+i≤p by omega]

theorem tally (l : 0<v.length) : count (trajectory v) v.length=v.count true := by
  rw [count,decoded (by omega),done (by omega)]

theorem raw_end (h : true ∈ v) (u : 2*v.length≤p) (b : Bool) :
    let t := contact v.length p b
    trajectory v t 2=true ∧ trajectory v t 9=b := by
  dsimp only
  rw [west h _ (by decide),west h _ (by decide),←Reel.west h (Nat.zero_le _) _ (by decide),
    ←Reel.west h (Nat.zero_le _) _ (by decide)]
  exact Reel.raw_end h (Nat.zero_le _) u b

theorem physical (a : 0<v.length) (l : allowed v j) :
    inspect v j=source (present v (j/2)) j := by
  by_cases c : j/2<2*v.length
  · simp only [inspect,reader,if_pos c,decoded c]
    exact (unpack (.inl (by rw [size];omega))).symm
  rw [done (by omega)]
  by_cases e : true ∈ v
  · have d := raw_end e (by omega : 2*v.length≤j/2) (decide (j%2=1))
    simp only [inspect,reader,if_neg c,instant,d.1,d.2,if_true,tally a,unpack l,
      view,final (by omega : 2*v.length≤j/2),stable (by omega : 2*v.length≤j/2)]
    split <;> split <;> simp_all <;> omega
  have g : j=4*v.length := by
    have := l.resolve_right e;omega
  subst j
  simp only [inspect,reader,if_neg c,last,finished e]
  have y := (sounded e).2.1
  rw [beat] at y
  rw [y,if_neg (by decide)]

theorem final (a : 0<v.length) (l : allowed v j) (h : 4*v.length≤j+2) :
    inspect v j=source v j := by
  rw [physical a l,done (by omega)]

theorem active (a : 0<v.length) (l : Reel.active v j) : ¬CTS.halted (inspect v j) := by
  rw [physical a (l.imp_left (by omega))]
  by_cases e : j<4*v.length
  · exact nonempty (.inl (by rw [size];omega))
  rw [done (by omega)]
  exact nonempty l

theorem productive (a : 0<v.length) (h : true ∈ v) (j : Nat) :
    ¬CTS.halted (inspect v j) ∧ ¬double (beat v) j :=
  ⟨active a (.inr h),(quiet h).absent _⟩

theorem exhausted (a : 0<v.length) (h : true ∉ v) :
    First (fun j => CTS.halted (inspect v j)) (4*v.length) ∧
      First (double (beat v)) (instant v.length (4*v.length)) := by
  refine ⟨⟨?_,fun _ u => active a (.inl u)⟩,stopped h⟩
  dsimp only
  rw [final a (.inl (Nat.le_refl _)) (by omega),finished h];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
