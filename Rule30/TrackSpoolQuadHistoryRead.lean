import Rule30.TrackSpoolQuadHistory

/-! Full X and Y scripts from the return itself and from T−5. -/
namespace Rule30.TrackSpool.Quad.History
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Switch (text sample full select address data pick input phase)
set_option Elab.async false
set_option maxHeartbeats 1800000

def read (P : Word) (x : Row) (s : Nat) (z : Int) (p y : Bool)
    (n : Nat) (atPos : Nat → Nat) (u : Bool → Word) : Switch.Config P :=
  let f := fun (j : Nat) (b : Bool) =>
    sample (literal x s (along (z-8) (radius P) (atPos j)) b) (text P p y (u b))
  ⟨Weave.slot (constant x s z p),
    (List.ofFn fun i : Fin n => f i false ++ f i true).flatten⟩
def earlyRead (P : Word) (x : Row) (s : Nat) (z : Int) (h t k : Nat) (y : Bool) :=
  if k=h+2 then read P x s z (phase t) y (Switch.count t) id (Track.emit P)
  else read P x s z (decide (k=h+1)) y (Switch.width h t k)
    (fun i => address h t (2^k*i)) (fun b => [b])

def packet (P : Word) (x : Row) (s : Nat) (z : Int) (p f y : Bool) :=
  let g := fun a b => sample (route x s z a b) (text P f y (Switch.piece P p a b))
  g false false ++ g false true ++ g true true
def packets (P : Word) (x : Row) (s : Nat) (z : Int) (p f y : Bool) : Nat → Word
  | 0 => []
  | n+1 => packet P x s z p f y ++ packets P x s (lower z (radius P)) p f y n
def midRead (P : Word) (x : Row) (s : Nat) (z : Int) (h t : Nat) (y : Bool) :
    Switch.Config P :=
  let f := flag x s (z-8) (radius P) (lanes h t)
  ⟨Weave.slot f,packets P x s (z-8) (phase t) f y (Switch.count t)⟩

variable {P w : Word} {h t k n m e s : Nat} {z : Int} {x : Row} {p b : Bool} {q : Q}

theorem seen (d : Installed x (date e) z P (radius P) h t w)
    (a : P≠[]) (f : Front.East x z) (p y : Bool) (atPos : Nat → Nat)
    (u : Bool → Word) (l : ∀v,(u v).length≤P.length+1) (v : Fin n → Bool)
    (g : ∀i,(data h t w)[atPos i.val]?=some (v i)) :
    read P (run x (date e+6)) (date e) z p y n atPos u=
      Switch.config P p y ((List.ofFn v).flatMap u) := by
  simp only [read,stable f,Switch.config]
  congr 1
  apply Switch.assemble
  intro i
  obtain ⟨_,_,r⟩ := element d (g i)
  have u₀ (c : Bool) :
      sample (literal (run x (date e+6)) (date e) (along (z-8) (radius P) (atPos i)) c)
        (text P p y (u c))=if decide (v i=c) then text P p y (u c) else [] := by
    apply measured a (Nat.le_trans (Switch.fit _ _ _ (l c)) (sized _))
    intro j t b
    exact initialPins r (by unfold radius;omega) _ _
  rw [u₀,u₀];cases v i <;> simp

theorem initialStage (d : Installed x (date e) z P (radius P) h t w)
    (a : P≠[]) (f : Front.East x z) (l : w.length=full h t) (r : k≤h+2) (y : Bool) :
    earlyRead P (run x (date e+6)) (date e) z h t k y=
      Code.epoch (Switch.source P w) (2*k+y.toNat) := by
  rw [earlyRead,Switch.epoch]
  split
  · rename_i j
    rw [j,Switch.expansion P l]
    apply seen d a f (phase t) y id (Track.emit P)
      (by intro v;cases v <;> simp [Track.emit])
      (fun i : Fin (Switch.count t) => input w (pick h i))
    intro i
    rw [data,id,List.getElem?_append_left (by rw [select,List.length_ofFn];exact i.isLt),
      select,List.getElem?_ofFn,dif_pos i.isLt]
  have c : k≤h+1 := by omega
  have v := seen d a f (decide (k=h+1)) y (fun i => address h t (2^k*i))
    (fun b => [b]) (by simp) (fun i : Fin (Switch.width h t k) => input w (2^k*i))
    (fun i => Switch.literal w (Switch.addresses c i.isLt))
  rw [List.flatMap_singleton'] at v
  rw [Switch.early P l c];exact v

theorem trace (d : Live x s z q (layer P p (radius P) m b))
    (a : P≠[]) (f y : Bool) :
    packet P (run x (s+1)) s z p f y=text P f y (Switch.piece P p q.lo b) := by
  have h (e c : Bool) (l : c=false → e=false) :
      sample (route (run x (s+1)) s z e c) (text P f y (Switch.piece P p e c))=
        if decide (q.lo=e ∧ b=c) then text P f y (Switch.piece P p e c) else [] := by
    apply measured a (Nat.le_trans (Switch.supplied _ _ _ _ _ _) (sized _))
    intro i v
    exact selected d e c (by unfold radius index;cases c <;> cases e <;> simp <;> omega) l
  simp only [packet,h false false (by simp),h false true (by simp),h true true (by simp)]
  cases q.lo <;> cases b <;> simp [Switch.piece,Switch.empty]

theorem complete (d : Live x s z q (ribbon P p (radius P) m w))
    (a : P≠[]) (l : m≤w.length) (f y : Bool) :
    packets P (run x (s+1)) s z p f y m=text P f y (Switch.writes P p q.lo (w.take m)) := by
  induction m generalizing w q z with
  | zero => exact (Switch.empty _ _ _).symm
  | succ m ih =>
    cases w
    · simp at l
    rw [packets,trace (firstLayer d) a,ih (pass d) (by simpa using l),
      List.take_succ_cons,Switch.writes,Switch.join,update,if_neg (by omega),low]

theorem middle (d : Installed x s z P (radius P) h t w)
    (a : P≠[]) (e : P.length%2=0) (l : w.length=full h t) (y : Bool) :
    midRead P (run x (s+1)) s z h t y=
      Code.epoch (Switch.source P w) (2*(h+3)+y.toNat) := by
  have k : (Switch.data h t w).take (Switch.count t)=select h t w := by
    have f : (select h t w).length=Switch.count t := List.length_ofFn
    rw [Switch.data,←f,List.take_left]
  have r := finish d
  rw [size,k,(first _ _ false _ _).1] at r
  have m : Switch.count t≤(Switch.data h t w).length := by rw [size,lanes];omega
  simp only [midRead,r,complete d a m,k,Switch.epoch,Switch.after e l];rfl

end Rule30.TrackSpool.Quad.History
