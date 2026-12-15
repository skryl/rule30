import Rule30.DoubleLiveRoute
import Rule30.TwoLiveTap

/-!
Decode five uncombined beads from five fixed sites at a frame boundary.
The two current beads are literal. The later ones have fixed XOR masks
computed from the earlier beads. The program bit is literal on every
successful comparison, even when that program bit disables the alarm.
-/
namespace Rule30.Double.Live.Route

structure Beads where
  b : Bool
  c : Bool
  b' : Bool
  c' : Bool
  select : Bool
  deriving DecidableEq

private def key (b c b' c' : Bool) :=
  if b then (if c then !b' && c' else !(b' && c')) else (if c then !b' else b' && c')

/-- All five samples are taken simultaneously at the start of the test. -/
def read (z : Row) : Beads :=
  let u := z (-57)
  let v := z (-59)
  let a := z (-121) ^^ (u || v)
  let d := z (-123) ^^ (u || (v && a))
  ⟨u,v,a,d,z (-185) ^^ key u v a d⟩

private def sample (u v a d e : Bool) :=
  level (fun n => if n=0 then u else if n=1 then a else e)
    (fun n => if n=0 then v else d)

private def headBit (f : Train) (k : Nat) := (pack f k).headD false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem direct : ∀ u v a d e : Bool,
    let f := sample u v a d e
    headBit f 57=u ∧ headBit f 59=v ∧ headBit f 121=(a ^^ (u || v)) ∧
    headBit f 123=(d ^^ (u || (v && a))) ∧ headBit f 185=(e ^^ key u v a d) := by
  decide +kernel

variable {z : Row} {b c : Train}

theorem raw (h : Fits z b c) :
    z (-57)=b 0 ∧ z (-59)=c 0 ∧ z (-121)=(b 1 ^^ (b 0 || c 0)) ∧
    z (-123)=(c 1 ^^ (b 0 || (c 0 && b 1))) ∧ z (-185)=(b 2 ^^ key (b 0) (c 0) (b 1) (c 1)) := by
  let f := sample (b 0) (c 0) (b 1) (c 1) (b 2)
  have value (i : Nat) (l : i≤185) : z (-↑i)=headBit f i := by
    rw [h i,headBit,pack_eq,List.ofFn_succ]
    change west (level b c) i 0=west f i 0
    apply west_congr
    intro j g
    rw [Nat.zero_add]
    by_cases short : j<128
    · rcases show j/64=0 ∨ j/64=1 by omega with a|a <;>
        simp only [level,f,sample,a] <;> rfl
    simp only [level,f,sample,show j/64=2 by omega,if_neg (show j%64≠59 by omega)]
    rfl
  have s := direct (b 0) (c 0) (b 1) (c 1) (b 2)
  exact ⟨(value 57 (by decide)).trans s.1,(value 59 (by decide)).trans s.2.1,
    (value 121 (by decide)).trans s.2.2.1,(value 123 (by decide)).trans s.2.2.2.1,
    (value 185 (by decide)).trans s.2.2.2.2⟩

theorem read_eq (h : Fits z b c) :
    read z=⟨b 0,c 0,b 1,c 1,b 2⟩ := by
  obtain ⟨p,q,u,v,e⟩ := raw h
  simp only [read,p,q,u,v,e,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem read_at (h : Fits z b c) (n : Nat) :
    read (run z (64*n))=⟨b n,c n,b (n+1),c (n+1),b (n+2)⟩ :=
  read_eq (h.after n)

/-- The actual comparison exposes its unmasked program bit. -/
theorem literal (h : Fits z b c) (p : b 0=true) (q : c 0=true)
    (u : b 1=false) (v : c 1=false) : z (-185)=b 2 := by
  rw [(raw h).2.2.2.2,p,q,u,v]
  exact Bool.xor_false _

end Rule30.Double.Live.Route
