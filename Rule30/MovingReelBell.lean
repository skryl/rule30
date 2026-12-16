import Rule30.MovingReelChime

/-! One common eventual western profile for both values of the
incoming bit and every eastern exterior, at each chosen distance,
arming setting and polarity. -/
namespace Rule30.MovingReel
open ForwardLoom.Braid (view)
open Diagonal.Packets.Spatial (determines)
open Diagonal.Packets.Ground (right)

def bell (m : Nat) (b a : Bool) (s : Register) (e : Row) :=
  assign (fun i => if i<sourceSite m then remote m a (ringing b) (i-sourceSite m) else e i)
    (sourceSite m) s.a s.b s.c

theorem bell.wired (m : Nat) (b a : Bool) (s : Register) (e : Row) :
    Wired (bell m b a s e) (ringing b) m a s := by
  constructor
  · intro i l
    rw [view,bell,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show sourceSite m+i-sourceSite m=i by omega]
  have q := rawHolds (view (bell m b a s e) (sourceSite m))
  simp [view,bell,assign,show sourceSite m+2≠sourceSite m by omega,
    show sourceSite m+1≠sourceSite m by omega] at q
  exact q

theorem bell.edge (m : Nat) (b a : Bool) (s r : Register) (e h : Row) (i : Int) (l : i<0) :
    bell m b a s e i=bell m b a r h i := by
  have u : i<sourceSite m := by unfold sourceSite;omega
  simp only [bell,assign,if_neg (show i≠sourceSite m by omega),
    if_neg (show i≠sourceSite m+1 by omega),if_neg (show i≠sourceSite m+2 by omega),if_pos u]

theorem chime.cyclic (b : Bool) : Cyclic (chime b) 1 1 := by
  refine ⟨by decide,?_⟩
  intro k l
  simp [chime,show k≠0 by omega]

theorem bell.west (m : Nat) (b a : Bool) :
    ∃ u d : Nat,0<d ∧ ∀s e,∀ i≤(-1:Int)-u,bell m b a s e (i-d)=bell m b a s e i := by
  let r := save false
  let h : Row := fun _ => false
  let z := bell m b a r h
  let T := receiveTime m+period*2
  let S := receiveTime m+period*1
  have y := (bell.wired m b a r h).ring
  have q : supply (chime b) 2=supply (chime b) 1 := (chime.cyclic b).same
  have v := determines (r:=z) (a:=(-1:Int)-↑T)
    (d:=period) (by unfold period;omega) (s:=S) (t:=T) (by unfold S T period;omega) (by
      intro i l
      unfold right z T S
      rw [run_add,run_add (bell _ _ _ _ _) (receiveTime m) (period*1),
        (y.each 2).1 _ (by unfold T at l;omega),(y.each 1).1 _ (by unfold T period at *;omega),
        Nat.zero_add,Nat.zero_add,q]
      congr 1
      unfold period;omega)
  obtain ⟨u,d,l,_,g⟩ := v.repeats
  refine ⟨T+u,d,l,?_⟩
  intro s e i j
  exact (bell.edge _ _ _ s r e h _ (by omega)).trans
    ((g i (by omega)).trans (bell.edge _ _ _ r s h e _ (by omega)))

theorem bell.east (m : Nat) (b a : Bool) (s : Register) (e : Row)
    (i : Int) (u : sourceSite m+2<i) : bell m b a s e i=e i := by
  rw [bell,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem Wired.repeatVeto {m k : Nat} {a b : Bool} {s : Register} {x : Row}
    (g : Wired x (ringing b) m a s) (l : k≤m) (t : Nat) :
    testColumn (monitored x m k) t ↔ repeatsAt m t ∧ armed b a (!s.answer)=true := by
  have h := bell.wired m b a (contrast s) (fun _ => false)
  rw [g.sameAlarm h (supply.uniform (chime b)) l (contrast.answer s),
    (h.recurring t).2,contrast.answer]

end Rule30.MovingReel
