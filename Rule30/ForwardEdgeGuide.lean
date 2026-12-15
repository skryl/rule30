import Rule30.ForwardEdgeSeed

/-!
The initial survey and the marker run simultaneously. The marker
is already parked before each report, and the pulse selected by
that report is still in the future. All counts are zero based.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data budget launch)
open CTS (Program)
open Rotor.Front.Pair.Compass.Pulse (Word)
open ForwardBounce (Desk point Read scale level)
open ForwardLocal (now probe Fast total rate within)

inductive Guide (d : Nat) : Bool → Desk → Port → Port → Prop
  | done {a z b r y first} : Read (probe d) a none b →
      now d z.pose<now d b → now d b<r →
      Turn d z (finish first) r y → Guide d first a z y
  | step {a z b r y v first bit} : Read (probe d) a (some bit) b →
      now d z.pose<now d b → now d b<r →
      Turn d z (choice first bit) r y → Guide d false b y v → Guide d first a z v

variable {d O n j T U K r : Nat} {p : Program} {a b : Desk} {Ready : Desk → Prop}
  {z y v : Port} {first : Bool} {w : Word}

theorem Guide.unique (f : Fast O d Ready) (g : Guide d first a z y)
    (h : Guide d first a z v) : y=v := by
  induction g generalizing v with
  | done g _ _ i =>
    cases h with
    | done _ _ _ k => exact (i.unique k).2
    | step h _ _ _ _ => have := (g.unique f.toFollows h).1;contradiction
  | step g _ _ i _ ih =>
    cases h with
    | done h _ _ _ => have := (g.unique f.toFollows h).1;contradiction
    | step h _ _ k m =>
      obtain ⟨e,rfl⟩ := g.unique f.toFollows h
      obtain rfl := Option.some.inj e
      obtain rfl := (i.unique k).2
      exact ih m

private theorem in_time (m : At p O z j T)
    (u : budget (data p).length O+r=budget (data p).length U+z.pose.lag)
    (e : T+2^j≤O+b.time) (v : O+b.time+K≤U)
    (g : b.lag<budget (data p).length K) :
    now (data p).length z.pose<now (data p).length b ∧ now (data p).length b<r := by
  have l := total (data p).length z.pose O
  rw [m.date] at l
  have a := within (data p).length e
  have c := within (data p).length v
  rw [ForwardDuet.times] at a c
  have := total (data p).length b O
  have := m.early
  omega

theorem guide (f : Fast O (data p).length Ready)
    (g : Ready a) (v : O+a.time=point false n w)
    (m : At p O z (3*n) (entry first n w)) :
    ∃ y, Guide (data p).length first a z y ∧ At p O y (level n w+1) (14*scale n w) := by
  induction w generalizing n a first z with
  | nil =>
    obtain ⟨b,_,h,j,k,_⟩ := f.last g 0 v
    obtain ⟨r,y,l,t,e⟩ := m.turn (finish first) (end_select first n)
      (by simp [level,Queue.limit]) (end_level n [])
    have s : scale n []=2^(3*n) := by simp [scale,level,Queue.limit]
    rw [←rate] at k
    have i : entry first n []+2^(3*n)≤O+b.time := by
      rw [entry,Queue.vacant,j,s]
      split <;> omega
    obtain ⟨u,p⟩ := in_time m e i (by rw [j];omega) k
    exact ⟨_,.done h.read u p l,t⟩
  | cons bit w ih =>
    obtain ⟨b,h,g',v'⟩ := f.toFollows.pop g v
    have k := early_read f g v h
    obtain ⟨r,y,l,t,e⟩ := m.turn (choice first bit) (select first bit n w)
      (by omega) (entered (n+1) w)
    change O+b.time=launch (3*(n+1)) w+2^(3*(n+1)) at v'
    have i : entry first n (bit::w)+2^(3*n)≤O+b.time := by
      rw [entry,v',Nat.mul_succ,←Queue.pop (3*n) bit w,Nat.pow_add 2 (3*n) 3,show 2^3=8 from rfl]
      split <;> omega
    obtain ⟨u,p⟩ := in_time m e i (by rw [entry,v',if_neg (by decide)];omega) k
    obtain ⟨q,o,s⟩ := ih g' v' t
    rw [scale,ForwardBounce.level_pop]
    exact ⟨_,.step h u p l o,s⟩

end Rule30.ForwardEdge
