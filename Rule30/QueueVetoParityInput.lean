import Rule30.QueueVetoParityCode

/-! The mounted carrier keeps enough of the upper initial
strip to distinguish every raw input of a fixed width. In
particular, equal Hamming weights do not conflate inputs. -/
namespace Rule30.QueueVeto.Parity
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)

theorem ending (v : Word) : pairs (v++[true])=pairs v++[false,true] := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [pairs,ih]

theorem last (w : Word) (b : Bool) : ∃ u, input w b=u++[true] := by
  rw [input,tail,List.replicate_succ',←List.append_assoc (w.map (!·)),ending]
  exact ⟨false::false::(pairs w++(code b++(pairs (w.map (!·)++List.replicate w.length true)++[false]))),
    by simp [List.append_assoc]⟩

theorem interval (w : Word) (b : Bool) :
    3*2^count w.length+3≤entry w b ∧ entry w b≤4*2^count w.length+1 := by
  obtain ⟨v,g⟩ := last w b
  have p := lengthInput w b
  rw [g,List.length_append,List.length_singleton] at p
  have z := Queue.Binary.bounds v
  rw [Nat.pow_succ] at z
  rw [entry,age,g,Queue.Binary.appended,←p,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,
      show body [true]=2 from rfl]
  omega

theorem saved (w : Word) (b : Bool) (i : Int) (l : ref.tap (count w.length)<i) :
    bare w b i=ref.row (bias w.length+entry w b) i := by
  have q : ref.tap (cursor w)<i := by
    rcases Nat.eq_or_lt_of_le (show count w.length≤cursor w by unfold cursor;omega) with h|h
    · rwa [←h]
    exact Int.lt_trans (ref.decreasing h) l
  have r := preserved w b 0 i q
  rwa [Nat.mul_zero,Ruler.origin,Nat.add_zero] at r

private theorem inject {n a b : Nat} (l : a≤b) (h : b<a+2^count n)
    (e : ∀ i>ref.tap (count n), ref.row (bias n+a) i=ref.row (bias n+b) i) : a=b := by
  have f : 2^count n∣b-a := by
    rw [←ref.period (bias n+a),ref.band]
    intro i s _
    rw [Nat.add_assoc,Nat.add_sub_of_le l]
    exact (e i s).symm
  by_cases g : 0<b-a
  · have := Nat.le_of_dvd g f
    omega
  omega

private theorem readPairs {u v : Word} {b c : Bool} (x y : Word) (a : u.length=v.length)
    (e : pairs u++(code b++x)=pairs v++(code c++y)) : u=v ∧ b=c := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,(List.cons.inj e).1⟩
    | cons f v => simp at a
  | cons f u ih =>
    cases v with
    | nil => simp at a
    | cons g v =>
      simp only [pairs,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih (by simpa using a) e.2.2
      exact ⟨by rw [e.2.1],rfl⟩

theorem faith {u v : Word} {b c : Bool} (a : u.length=v.length)
    (e : ∀ i>ref.tap (count u.length),bare u b i=bare v c i) : u=v ∧ b=c := by
  have z (i : Int) (h : ref.tap (count u.length)<i) :
      ref.row (bias u.length+entry u b) i=ref.row (bias u.length+entry v c) i := by
    rw [←saved u b _ h,e _ h]
    rw [a] at h ⊢
    exact saved v c _ h
  have p := interval u b
  have q := interval v c
  rw [←a] at q
  have j : entry u b=entry v c := by
    rcases Nat.le_total (entry u b) (entry v c) with l|l
    · exact inject l (by omega) z
    exact (inject (n:=u.length) l (by omega) (fun i h => (z i h).symm)).symm
  rw [entry,entry,age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul] at j
  have m : input u b=input v c := Queue.Binary.injective _ _ (by omega)
  exact readPairs (pairs (tail u)) (pairs (tail v)) a (List.cons.inj (List.cons.inj m).2).2

theorem high (u : Word) (b : Bool) : start u b (roof u b)=true := by
  rw [start,Copper.place,roof,show site u b+ -site u b=0 by omega,header _ _ _ (by omega)]
  exact top 0

theorem distinct {u v : Word} {b c : Bool} (a : u.length=v.length)
    (e : start u b=start v c) : u=v ∧ b=c := by
  have p : roof u b=roof v c := by
    rcases Int.lt_trichotomy (roof u b) (roof v c) with l|l|l
    · have q := right u b _ l
      rw [e,high] at q
      contradiction
    · exact l
    have q := right v c _ l
    rw [←e,high] at q
    contradiction
  apply faith a
  intro i _
  unfold roof at p
  have r := congrFun e (i-site u b)
  rwa [start,start,Copper.place,Copper.place,
    show site u b+(i-site u b)=i by omega,show site v c+(i-site u b)=i by omega] at r

end Rule30.QueueVeto.Parity
