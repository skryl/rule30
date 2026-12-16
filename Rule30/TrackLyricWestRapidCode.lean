import Rule30.TrackLyricWestRapidLimit
import Rule30.DoubleRelayBobbinTrackQuadrants
import Rule30.DoubleRelayBobbinUniversalDigits
import Rule30.TrackLyricMagnitude

/-! The fixed compiler is injective on the input counters. The first
high of each Track block identifies its symbol. Then the array decoder
and the prime-exponent decoder recover the original counters. -/
namespace Rule30.TrackLyric.West.Rapid.Code
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 2000

theorem woven {u v : Word} (e : Weave.input u=Weave.input v) : u=v := by
  induction u generalizing v with
  | nil => exact ((Weave.empty v).mp e.symm).symm
  | cons b u ih =>
    cases v with
    | nil => have := (Weave.empty (b::u)).mp e;contradiction
    | cons a v =>
      rw [Weave.input,Weave.input,List.flatMap_cons,List.flatMap_cons] at e
      have l : a=b := by cases a <;> cases b <;> first | rfl | simp [Weave.letter] at e
      subst a
      exact congrArg (b::·) (ih ((List.append_right_inj _).mp e))

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem firstHigh (s : Sym α) (w : Word) :
    (a.block c (a.program c) s++w).findIdx id=(a.program c).findIdx id+a.place s := by
  have x : (a.program c).findIdx id<(a.program c).length :=
    List.findIdx_lt_length_of_exists ⟨true,List.mem_of_getElem? (a.high_even c),rfl⟩
  have y : (Track.Z (a.place s)).findIdx id=(Track.Z (a.place s)).length :=
    List.findIdx_eq_length_of_false (by intro b h;exact (List.mem_replicate.mp h).2)
  rw [Alphabet.block,Track.frame,List.append_assoc,List.append_assoc,
    List.findIdx_append,y,if_neg (Nat.lt_irrefl _),List.findIdx_append,if_pos x,Z_length]

theorem alphabet {u v : List (Sym α)} (e : a.raw c u=a.raw c v) : u=v := by
  have nz (s : Sym α) (v : List (Sym α)) : a.raw c (s::v)≠[] := by
    rw [←List.length_pos_iff,Alphabet.raw,Alphabet.tape,List.flatMap_cons,
      List.length_append,Alphabet.block_length]
    have := a.program_wide c
    have := a.base
    omega
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => exact False.elim (nz b v e.symm)
  | cons b u ih =>
    cases v with
    | nil => exact False.elim (nz b u e)
    | cons d v =>
      rw [Alphabet.raw,Alphabet.raw,Alphabet.tape,Alphabet.tape,List.flatMap_cons,
        List.flatMap_cons] at e
      have h := congrArg (fun w : Word => w.findIdx id) e
      dsimp only at h
      rw [firstHigh,firstHigh] at h
      obtain rfl := a.injective _ _ (Nat.add_left_cancel h)
      exact congrArg (b::·) (ih ((List.append_right_inj _).mp e))

theorem decode {u v : List α} (e : a.input c u=a.input c v) : u=v := by
  rw [Alphabet.input,Alphabet.input] at e
  have h := (List.append_left_inj _).mp (alphabet a c e)
  cases u <;> cases v <;> simp only [Track.mark,List.cons.injEq,Sym.cell.injEq] at h ⊢
  all_goals first | rfl | contradiction | exact ⟨h.1.2,
    (List.map_inj_right (f:=Sym.cell false) (by intro x y p;exact (Sym.cell.inj p).2)).mp h.2⟩

def tape (b : Two.CM.Table) (x y : Nat) :=
  Fixed.input (Two.CM.program b) (Two.CM.start b ⟨0,x,y⟩)

theorem source (b : Two.CM.Table) (x y i j : Nat)
    (h : tape b x y=tape b i j) : Half.amount b x y=Half.amount b i j := by
  change Weave.input (Binary.word Universal.program (Half.start b x y))=
    Weave.input (Binary.word Universal.program (Half.start b i j)) at h
  have h1 := woven h
  rw [Binary.word,Binary.word] at h1
  have h2 := decode _ _ h1
  have h3 := congrArg (List.map Weave.Counter.Small.expand) h2
  rw [Weave.Counter.Small.start,Weave.Counter.Small.start] at h3
  have h4 := congrArg Weave.Counter.read h3
  rw [Weave.Counter.read_compact,Weave.Counter.read_compact] at h4
  exact congrArg Two.Config.x (Option.some.inj h4)

theorem digit (b : Two.CM.Table) (x y : Nat) :
    Universal.exponent 11 (Half.amount b x y)=x := by
  simp only [Half.amount,Half.start,Universal.initial,Universal.number,Universal.xDigit]
  rfl

theorem remove (b : Two.CM.Table) {x y i j : Nat} (h : tape b x y=tape b i j) : x=i :=
  (digit b x y).symm.trans
    ((congrArg (Universal.exponent 11) (source b x y i j h)).trans (digit b i j))

end Rule30.TrackLyric.West.Rapid.Code
