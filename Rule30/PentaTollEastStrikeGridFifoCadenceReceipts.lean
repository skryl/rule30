import Rule30.PentaTollEastStrikeGridFifoCadenceStream

/-! List the stream indices needed by the receiver. Equality on a
successful list preserves both the decision and the list itself.
A finite recording can therefore check that it contains every sample
on which its own report depends. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Settings
open ForwardLoom.Spur.Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1400

variable (c : Settings) (f g : Bits)

def scan (r : Nat) : List Nat :=
  (List.range (c.cap r+1)).flatMap fun i : Nat =>
    [c.stamp r (2^r) ((c.d:Int)-i), c.stamp r 0 ((c.d:Int)-i)]

def point (r n : Nat) := c.stamp r n (c.tap f r)

def request (i : Nat) (v : Hands) :=
  c.scan (3*i+1) ++ c.scan (3*i+26) ++
    [c.point f (3*i+1) 0,
     c.point f (3*i+26) (c.baseline f i 0),
     c.point f (3*i+26) (c.baseline f i 1),
     c.point f (3*i+1) (c.date f i v),
     c.point f (3*i+26) (c.date f i v)]

def receipts : Nat → List Nat
  | 0 => []
  | i+1 => receipts i ++ c.request f i (c.hands f i)

theorem sameFirst (m : Nat) (h : ∀i,i≤m → f i=g i) :
    Odometer.first f m=Odometer.first g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Odometer.first,Odometer.first,ih (fun i b => h i (by omega)),
      h _ (Nat.le_succ_of_le (Odometer.first_spec _ _).1)]

theorem sameTap (r : Nat) (h : ∀t∈c.scan r,f t=g t) : c.tap f r=c.tap g r := by
  rw [tap,tap]
  have m (i : Nat) (l : i≤c.cap r) :
      c.delta f r i=c.delta g r i := by
    have a : i∈List.range (c.cap r+1) := List.mem_range.mpr (by omega)
    have p := h (c.stamp r (2^r) ((c.d:Int)-i)) (List.mem_flatMap.mpr ⟨i,a,.head _⟩)
    have q := h (c.stamp r 0 ((c.d:Int)-i)) (List.mem_flatMap.mpr ⟨i,a,.tail _ (.head _)⟩)
    simp only [delta,read,p,q]
  rw [sameFirst _ _ _ m]

theorem agreeAt {r : Nat} (n : Nat) (u : c.tap f r=c.tap g r)
    (e : f (c.point f r n)=g (c.point f r n)) :
    c.atRank f r n=c.atRank g r n := by
  change f (c.stamp r n (c.tap f r))=g (c.stamp r n (c.tap g r))
  rw [←u]
  exact e

theorem sameRequest (i : Nat) (v : Hands) (h : ∀t∈c.request f i v,f t=g t) :
    c.request f i v=c.request g i v ∧
    c.check f i v 1=c.check g i v 1 ∧ c.check f i v 26=c.check g i v 26 := by
  rw [request,List.forall_mem_append,List.forall_mem_append,List.forall_mem_cons,
    List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton] at h
  obtain ⟨⟨u,v'⟩,a,b,d,e,w⟩ := h
  have p := sameTap c f g _ u
  have q := sameTap c f g _ v'
  have x : c.bias f i=c.bias g i := by rw [bias,bias,agreeAt c f g _ p a]
  have y (n : Nat) : c.baseline f i n=c.baseline g i n := by rw [baseline,baseline,x]
  have b₀ := agreeAt c f g _ q b
  have b₁ := agreeAt c f g _ q d
  rw [y] at b₀ b₁
  have z : c.date f i v=c.date g i v := by
    rw [date,date,offset,offset,x]
    simp only [Quarter.count,Quarter.rotation,test,y,b₀,b₁]
  refine ⟨?_,?_,?_⟩
  · simp only [request,point,p,q,y,z]
  · rw [check,check,←z]
    exact agreeAt c f g _ p e
  rw [check,check,←z]
  exact agreeAt c f g _ q w

theorem sameHistory (i : Nat) (h : ∀t∈c.receipts f i,f t=g t) :
    c.receipts f i=c.receipts g i ∧ c.hands f i=c.hands g i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [receipts,List.forall_mem_append] at h
    obtain ⟨u,b⟩ := ih h.1
    obtain ⟨v,a,_⟩ := sameRequest c f g _ _ h.2
    rw [receipts,receipts,hands,hands,u,v,a,b]
    exact ⟨rfl,rfl⟩

theorem consistent (i : Nat) (h : ∀t∈c.receipts f (i+1),f t=g t) :
    c.receipts f (i+1)=c.receipts g (i+1) ∧ c.accepts f i=c.accepts g i := by
  refine ⟨(sameHistory c f g _ h).1,?_⟩
  rw [receipts,List.forall_mem_append] at h
  have b := (sameHistory c f g _ h.1).2
  obtain ⟨_,u,v⟩ := sameRequest c f g _ _ h.2
  simp only [accepts,bit,←b,u,v]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Settings
