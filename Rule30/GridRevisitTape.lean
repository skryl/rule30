import Rule30.GridRevisitSequence
import Rule30.GridFeedbackCapacity

/-!
Attach the repeated write theorem to the programmed literal tape.
Fix the common switch settings once for the two records. Thereafter
only a finite common extension beyond the final data cell may vary.
-/
namespace Rule30.Grid.Revisit
open Wire (Digits)
open Wire.Beat (clock)
open Feedback.Chain (Five row)
open Feedback.Read (date signal)
open Logic (Ternary)
open Interleaved (mix packed bounded)

def tape (g : Ternary) (h : Five) (n : Nat) (x s : Digits) :=
  row g h (mix (packed (n+1) x false) s)

def cut (n : Nat) : Int := -76-2*↑n

theorem recurrent (g : Ternary) (h : Five) (n : Nat) (x z s : Digits) :
    Shared (tape g h n x s) (tape g h n z s) := by
  have f (v : Digits) : Reset (row g h v) (-↑(Wire.Peres.index 0)-5) 224 := by
    rw [Feedback.Chain.installed]
    exact Wire.Store.returns (Wire.Peres.literal 0 (Logic.packet 0) _).1
  exact ⟨_,224,by decide,f _,f _⟩

theorem at_slot (g : Ternary) (h : Five) (w : Digits) (j : Nat) :
    row g h w (-75-↑j)=(clock 0 (-75-↑j) ^^ w j) := by
  rw [row,show (-75:Int)-↑j= -(49+↑(26+j:Nat)) by omega,Feedback.literal,
    Feedback.Chain.stream,if_neg (by omega),if_neg (by omega),show 26+j-26=j by omega]

theorem blank (g : Ternary) (h : Five) (n : Nat) (x : Digits) {s : Digits}
    (b : bounded n s) (j : Int) (l : j<cut n ∨ 0<j) :
    tape g h n x s j=clock 0 j := by
  rcases l with w|w
  · let i := (-75-j).toNat
    have r : (2*n+1)<i := by unfold i;unfold cut at w;omega
    rw [tape,show j= -75-↑i by unfold i;unfold cut at w;omega,at_slot,mix]
    split
    · rw [packed,if_neg (by omega)]
      split <;> simp
    rw [b.2 _ (by omega),Bool.xor_false]
  rw [tape,Feedback.Chain.installed,Logic.board,Wire.Stream.install,Wire.Beat.load,if_neg (by omega)]

theorem all_slots (g : Ternary) (h : Five) (n : Nat) (x z s : Digits) {u v : Row}
    (r : Patch (tape g h n x s) (tape g h n z s) u v (cut n)) (i : Nat) (l : i≤n) :
    let j := cut i
    u j=(clock 0 j ^^ x i) ∧ v j=(clock 0 j ^^ z i) ∧
      u (j+1)=(clock 0 (j+1) ^^ s i) ∧ v (j+1)=u (j+1) := by
  obtain ⟨a,b⟩ := r.east (cut i) (by unfold cut;omega)
  obtain ⟨c,d⟩ := r.east (cut i+1) (by unfold cut;omega)
  dsimp only
  rw [a,b,c,d,show cut i=(-75:Int)-↑(2*i+1:Nat) by unfold cut;omega,
    show (-75:Int)-↑(2*i+1:Nat)+1= -75-↑(2*i:Nat) by omega]
  simp only [tape,at_slot,Interleaved.odd,Interleaved.even,packed,if_pos (show i<n+1 by omega),
    and_self]

theorem outside (g : Ternary) (h : Five) (n : Nat) (x z : Digits) {s : Digits}
    (b : bounded n s) {u v : Row} (r : Patch (tape g h n x s) (tape g h n z s) u v (cut n)) :
    (∀ i<cut n,u i=v i) ∧ ∃ a, ∀ i,i<a ∨ 0<i → u i=clock 0 i ∧ v i=clock 0 i := by
  constructor
  · intro i l
    have f := r.pair i
    rw [blank g h n x b i (.inl l),blank g h n z b i (.inl l),Bool.xor_self] at f
    exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ f
  obtain ⟨j,f⟩ := r.finite
  refine ⟨min j (cut n),fun i l => ?_⟩
  have a : i<cut n ∨ 0<i := by omega
  have w : u i=tape g h n x s i ∧ v i=tape g h n z s i := by
    rcases l with e|e
    · exact f _ (by omega)
    exact r.east _ (by unfold cut;omega)
  exact ⟨w.1.trans (blank _ _ _ _ b _ a),w.2.trans (blank _ _ _ _ b _ a)⟩

/-- The station and which input is enabled are fixed before the
requested output word. The dates may depend on the request. -/
theorem records (g : Ternary) (h : Five) {n e : Nat} {x z : Digits}
    (c : date n+1=2^e) (d : ¬Product.Same x z (n+1)) (gap : Nat) :
    ∃ s p, bounded n s ∧
      (∀ start ds, CanWrite p (tape g h n x s) (tape g h n z s) (cut n) gap start ds) ∧
      run (tape g h n x s) (date n) 3≠run (tape g h n z s) (date n) 3 := by
  obtain ⟨i,l,f⟩ := Interleaved.earliest d
  obtain ⟨s,b,a⟩ := signal g h (by omega : i≤n) (Interleaved.packed_first f l false) c
  have w : Live (tape g h n x s) (tape g h n z s) (cut n) := by
    refine ⟨date n,?_⟩
    rw [Ruler.frame,Ruler.frame,show cut n+↑(date n)=3 by unfold cut date;omega]
    exact a
  obtain ⟨p,z⟩ := one_port w (recurrent _ _ _ _ _ _) gap
  exact ⟨s,p,b,z,a⟩

end Rule30.Grid.Revisit
