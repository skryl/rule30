import Rule30.DoubleRelayBobbinTrackLatchEdgeTrailer
import Rule30.DoubleRelayBobbinTrackLatchEdgeStripe
import Rule30.DoubleRelayBobbinTrackLatchEdgeLast

/-! Marker-preserving simulation. A legal production carries at least
one marked bank forward. Only the halting lane erases the whole train. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

variable {l : Lane} {v y : List (Sym α)} {w : List α} {t : Word}

def input (w : List α) := frameWord a c [] (mark true w ++ [.last]) 0
def Linked (w : List α) (t : Word) :=
  ∃u v k,Packed true w v ∧ t=frameWord a c u v k

theorem input_live (w : List α) : input a c w≠[] := by
  apply List.ne_nil_of_length_pos
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Lane.even.positive (enlarge a).base))
    (long a c _ _ _ .even (.inl rfl))

theorem start (hw : w≠[]) : Linked a c w (input a c w) :=
  ⟨[],_,0,Track.initial hw,rfl⟩

theorem live_frame (u : Word) (k : Nat) (i : inlet l) (e : live l=true)
    (r : Trace c ((enlarge a).extra c) l v y) :
    ∃z m,[false] ++ (view a l (frameWord a c u v k)).flatMap (emit (tag a c))=
      frameWord a c z y m := by
  have room : 0<(enlarge a).room c l :=
    Nat.lt_of_lt_of_le ((enlarge a).capacity_pos c) ((enlarge a).min_room c l)
  obtain ⟨m,f⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ k) room))
  obtain ⟨z,p⟩ := produce a c u i e r
  have q := congrArg (List.flatMap (emit (tag a c))) p
  rw [List.flatMap_append,List.flatMap_singleton,emit,if_neg (by decide),restore] at q
  refine ⟨z,m,?_⟩
  rw [read_frame a c u k i r (stripe a c i),e,f,List.flatMap_append,←List.append_assoc,q]
  rfl

theorem stop_frame (u : Word) (k : Nat) (i : inlet l) (e : live l=false)
    (r : Trace c ((enlarge a).extra c) l v y) :
    ∃n,(view a l (frameWord a c u v k)).flatMap (emit (tag a c))=Z n := by
  obtain ⟨n,g⟩ := halted a c u i e r
  rw [read_frame a c u k i r (stripe a c i),g,e,←Z,←Z_add,Alphabet.zero_emit]
  exact ⟨_,rfl⟩

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
include ne

theorem step (hw : Ready c w) (rel : Linked a c w t) :
    ∃h,t.length%2^(h+2)=2^h ∧ 2*2^(h+2)≤t.length ∧
      if kind c w=.halt then ∃n,Select (P a c++[false]) t h=Z n
      else t[t.length-2^h]?=some true ∧
        Linked a c (Track.step c w) ([false] ++ Select (P a c++[false]) t h) := by
  obtain ⟨u,v,k,p,rfl⟩ := rel
  obtain ⟨y,r,n⟩ := trace c ((enlarge a).extra c) ne hw p
  obtain ⟨h,d,o⟩ := entry_case (enlarge a) c w
  have i := entry_inlet c w
  have f := end_frame a c u k i r
  rw [d,o] at f
  have b := long a c u v k _ i
  rw [d] at b
  refine ⟨h,finish_mod f,b,?_⟩
  rw [P_last,Select,←d,←o,←view]
  by_cases z : kind c w=.halt
  · rw [if_pos z]
    exact stop_frame a c u k i (by rw [entry,z];rfl) r
  rw [if_neg z]
  have g := (entry_live c w).mpr z
  have hbit := final_bit a c u v k (flag a c i g)
  dsimp only at hbit
  rw [d,show 2^(h+2)/4=2^h by rw [Nat.pow_add,Nat.mul_div_cancel _ (by decide)]] at hbit
  obtain ⟨j,m,hj⟩ := live_frame a c u k i g r
  exact ⟨hbit,j,y,m,n z,hj⟩

theorem simulation : Simulation c (P a c) (Linked a c) := by
  refine ⟨?_,?_⟩
  · rintro _ _ ⟨_,_,_,p,_⟩
    exact p.active
  intro w t hw rel
  obtain ⟨h,d,e,q⟩ := step a c ne hw rel
  refine ⟨h,d,e,?_⟩
  by_cases z : kind c w=.halt
  · rw [if_pos z] at q ⊢
    exact q
  rw [if_neg z] at q ⊢
  exact q.2

theorem safety : SafeStep c (P a c) (Linked a c) := by
  intro w t hw rel z
  obtain ⟨h,d,_,q⟩ := step a c ne hw rel
  rw [if_neg z] at q
  exact ⟨h,d,q⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
