import Rule30.DoubleRelayBobbinTrackHeddleSettleSharp

/-! On an ordinary settled low return, two actual sites at that
return decide the next bit. A single change at either site vetoes
a rise, keeping every other cell untouched. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
open Center.Reverse (word short)
open Center.Masks (zeroes zeroes_bit)
set_option Elab.async false

variable {x : Row} {n : Nat}

def put (x : Row) (j : Int) (b : Bool) : Row := fun i => if i=j then b else x i

private theorem word_put (z : Row) (i : Int) (n k : Nat) (b : Bool) (h : k<n) :
    word (put z (i+↑k) b) i n + (z (i+↑k)).toNat*2^k =
    word z i n + b.toNat*2^k := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      have e (j : Int) (l : i<j) (m : Nat) : word (put z i b) j m=word z j m := by
        induction m generalizing j with
        | zero => rfl
        | succ m a => rw [word,word.eq_2 z,a _ (by omega),put,if_neg (by omega)]
      rw [Int.natCast_zero,Int.add_zero,word,word.eq_2 z,e _ (by omega),put,if_pos rfl,Nat.pow_zero]
      omega
    | succ k =>
      have e := ih (i+1) k (by omega)
      rw [show i+↑(k+1)=i+1+↑k by omega,word,word.eq_2 z,put,if_neg (by omega),Nat.pow_succ]
      simp only [←Nat.mul_assoc]
      omega

private theorem low (z : Row) (h : Ready z)
    (e : (pull 11 (zeroes 16 1)).testBit (word z 1 16)=true) :
    run z 11 2=false := by
  have g := through h e
  rw [zeroes_bit (by decide) (short ..),Center.word_bit _ _ (by decide)] at g
  simpa using g

theorem two (h : Ready x) (l : 8≤n) (g : run x (11*n) 2=false) :
    run x (11*(n+1)) 2 = (run x (11*n) 4 && !run x (11*n) 8) := by
  obtain ⟨s,f,e⟩ := survey h l
  rw [show 11*(n+1)=11*n+11 by omega,(f 11 (by decide)).1]
  have z := (f 0 (by decide)).1
  rw [Nat.add_zero,g] at z
  cases s
  · rw [choice,Nat.testBit_or,zeroes_bit (by decide) (short ..),
      Center.word_bit _ _ (by decide),high_bit _ (by decide),
      show (1+(↑(3:Nat):Int))=4 by decide,show (1+(↑(7:Nat):Int))=8 by decide] at e
    change false=_
    cases a : run x (11*n) 4 <;> cases b : run x (11*n) 8 <;> simp_all
  · simp only [choice,Nat.testBit_and,Bool.and_eq_true] at e
    have a := e.1.1
    have b := e.1.2
    rw [high_bit _ (by decide)] at a
    rw [zeroes_bit (by decide) (short ..),Center.word_bit _ _ (by decide)] at b
    change true=_
    symm
    rw [Bool.and_eq_true]
    exact ⟨a,b⟩
  contradiction

theorem veto (h : Ready x) (l : 8≤n) (g : run x (11*n) 2=false)
    (d : run x (11*(n+1)) 2=true) :
    let z := run x (11*n)
    z 4=true ∧ z 8=false ∧
    run (put z 4 false) 11 2=false ∧ run (put z 8 true) 11 2=false := by
  have c := (two h l g).symm.trans d
  rw [Bool.and_eq_true] at c
  have b : run x (11*n) 8=false := by simpa using c.2
  refine ⟨c.1,b,?_⟩
  obtain ⟨s,f,e⟩ := survey h l
  have y := (f 0 (by decide)).1
  rw [Nat.add_zero,g] at y
  rw [show 11*(n+1)=11*n+11 by omega,(f 11 (by decide)).1] at d
  have r : s=.rise := by cases s <;> first | rfl | contradiction
  rw [r] at e
  simp only [choice,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight] at e
  let z := run x (11*n)
  have a : z 4=true := c.1
  have v : z 8=false := b
  change run (put z 4 false) 11 2=false ∧ run (put z 8 true) 11 2=false
  have ready : Ready z := h.returning _
  constructor
  · apply low _ (ready.replace (fun i k => by rw [put,if_neg (by omega)]))
    have eq : word (put z 4 false) 1 16 + 8=word z 1 16 := by
      have eq := word_put z 1 16 3 false (by decide)
      simpa [a] using eq
    rw [show word (put z 4 false) 1 16=word z 1 16-8 by omega]
    exact e.2.1.2
  apply low _ (ready.replace (fun i k => by rw [put,if_neg (by omega)]))
  have eq := word_put z 1 16 7 true (by decide)
  have p : word (put z 8 true) 1 16=128+word z 1 16 := by simpa [v,Nat.add_comm] using eq
  rw [p]
  exact e.2.2

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
