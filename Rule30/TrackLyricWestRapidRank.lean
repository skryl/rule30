import Rule30.TrackLyricWestRapidCode

/-! The length of a genuine binary-compiler input at entry label zero
depends only on the dyadic rank of the packed universal counter. -/
namespace Rule30.TrackLyric.West.Rapid.Code
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000

variable {α : Type} {Q : Type}

theorem tail (b : Bool) (x : α) (u : List α) :
    Track.mark b (x::u)=Sym.cell b x::Track.mark false u := by cases u <;> rfl

theorem blocks (a : Alphabet α) (c : Controller α) (u v : List α)
    (l : u.length=v.length)
    (y : ∀x∈u,∀z∈v,c.kind x=c.kind z ∧ c.flag x=c.flag z)
    (b : Bool) : (a.raw c (Track.mark b u++[.last])).length=
      (a.raw c (Track.mark b v++[.last])).length := by
  induction u generalizing v b with
  | nil => obtain rfl := List.length_eq_zero_iff.mp l.symm;rfl
  | cons x u ih =>
    cases v with
    | nil => contradiction
    | cons z v =>
      rw [List.length_cons,List.length_cons] at l
      have r := ih v (Nat.succ.inj l) (fun t i r j =>
        y _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j)) false
      obtain ⟨e,d⟩ := y x List.mem_cons_self z List.mem_cons_self
      have w : Track.width c a.B (.cell b x)=Track.width c a.B (.cell b z) := by
        rw [Track.width,Track.width,e,d]
      rw [tail,tail,List.cons_append,List.cons_append,Alphabet.raw,Alphabet.raw,
        Alphabet.tape,Alphabet.tape,List.flatMap_cons,List.flatMap_cons,
        List.length_append,List.length_append,Alphabet.block_length,Alphabet.block_length,w]
      exact congrArg (_+·) r

theorem initial (p : Weave.Counter.Program Q) (s : Two.Config Q)
    (x : Weave.Counter.Small.Letter Q) (e : x∈Weave.Counter.Small.input s) :
    (Weave.Counter.Small.machine p).kind x=
      (if Weave.Counter.stopping p s.pc then Kind.halt else Kind.localStep) ∧
    (Weave.Counter.Small.machine p).flag x=false := by
  obtain ⟨c,i,rfl⟩ := List.mem_map.mp e
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp i
  simp only [Weave.Counter.Small.machine,Weave.Counter.Small.expand_shrink _
    (Weave.Counter.Small.origin_ok _ _ _)]
  exact ⟨rfl,rfl⟩

theorem length (b : Two.CM.Table) {x y i j : Nat}
    (r : Half.rank b x y=Half.rank b i j) : (tape b x y).length=(tape b i j).length := by
  let s := Half.start b x y
  let t := Half.start b i j
  change (Weave.input (Binary.word Universal.program s)).length=
    (Weave.input (Binary.word Universal.program t)).length
  rw [Weave.length,Weave.length]
  apply congrArg (8*·)
  apply blocks (Weave.Counter.Small.symbols Universal.size)
    (Weave.Counter.Small.machine Universal.program) (Weave.Counter.Small.input s)
    (Weave.Counter.Small.input t) _ _ true
  · rw [Weave.Counter.Small.input,Weave.Counter.Small.input,List.length_map,List.length_map,
      Weave.Counter.compact,Weave.Counter.compact,Weave.Counter.length,Weave.Counter.length,
      Weave.Counter.level,Weave.Counter.level,show s.y=0 from rfl,show t.y=0 from rfl,
      Nat.max_zero,Nat.max_zero]
    exact congrArg Weave.Counter.width r
  intro a d c f
  obtain ⟨h,l⟩ := initial Universal.program s a d
  obtain ⟨q,m⟩ := initial Universal.program t c f
  exact ⟨h.trans q.symm,l.trans m.symm⟩

theorem loaded (b : Two.CM.Table) (x y : Nat) : 0<(tape b x y).length := by
  change 0<(Weave.input (Binary.word Universal.program (Half.start b x y))).length
  rw [Weave.length]
  apply Nat.mul_pos (by decide)
  have h := (Weave.Counter.Small.symbols Universal.size).input_lower
    (Weave.Counter.Small.machine Universal.program)
    (Weave.Counter.Small.input (Half.start b x y))
  have a := (Weave.Counter.Small.symbols Universal.size).base
  rw [Nat.succ_mul] at h
  unfold Binary.word
  omega

end Rule30.TrackLyric.West.Rapid.Code
